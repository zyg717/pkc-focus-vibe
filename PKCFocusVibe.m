// PKCFocusVibe.m (v9)
// 修复 v8 三个实证失效点（2026-12-29 16:00~16:09 syslog）：
//   1. v8 的 PKCAddressInPKCImage 匹配 "PKC"，把自身 libPKCFocusVibe_v8.dylib 也当成 PKC
//      镜像并缓存其 __TEXT，导致 dlsym / UNNotificationRequest 的 caller 校验全部漏判。
//      v9 精确匹配 PKCWeChatTools 并显式排除自身，且遍历所有匹配镜像不缓存单个。
//   2. v8 在 constructor 里直接查 NSClassFromString(@"UNNotificationRequest")，
//      UserNotifications.framework 未加载 -> Nil -> hook 从未挂上（24 条通知 hasSound 全 0）。
//      v9 先 dlopen UserNotifications.framework 再 hook，并在 2s/8s/定时重扫中复查。
//   3. dyld lazy bind 会把 __la_symbol_ptr 里的 hook 还原，v8 只扫 0/2/8s 三次。
//      v9 只 patch PKCWeChatTools 自身的 _dlsym 与 _AudioServices*（系统库在 shared cache，
//      写只读页可能失败且没必要），并用定时器持续重扫以防还原。
//
// 目标链路（与 v7 震动行为一致，只修正通知音）：
//   - 抑制 PKC 全部自播通知音（SSID != 4095），彻底断掉不受专注/后台约束的自定义音。
//   - 给 PKC 本地通知补 UNNotificationSound.defaultSound，让 SpringBoard 统一播通知音：
//     响铃有声 / 侧边键静音无声 / 专注锁屏无声 / 前台后台锁屏一致。
//   - 4095 震动与 Taptic 仅按专注模式抑制，不动 AVAudioPlayer / AVAudioSession，保通话权限。
// 零外部依赖：不硬链接 UIKit / Intents / AVFoundation / UserNotifications。

#import <Foundation/Foundation.h>
#import <objc/runtime.h>
#import <objc/message.h>
#import <mach-o/dyld.h>
#import <mach-o/loader.h>
#import <mach-o/nlist.h>
#import <dlfcn.h>
#import <sys/mman.h>
#import <unistd.h>
#import <stdlib.h>
#import <string.h>
#import <stdint.h>
#import <pthread.h>
#import <stdarg.h>

typedef void (*PKCPlaySoundFn)(uint32_t);
typedef void (*PKCPlaySoundCompletionFn)(uint32_t, id);
typedef void *(*PKCDlsymFn)(void *, const char *);

static PKCPlaySoundFn origPlaySound = NULL;
static PKCPlaySoundFn origPlayAlertSound = NULL;
static PKCPlaySoundCompletionFn origPlaySoundWithCompletion = NULL;
static PKCDlsymFn origDlsym = NULL;

static IMP origImpactOccurred = NULL;
static IMP origImpactWithIntensity = NULL;
static IMP origNotificationOccurred = NULL;
static IMP origNotificationRequestInit = NULL;

static pthread_mutex_t PKCLogLock = PTHREAD_MUTEX_INITIALIZER;
static int patchedSlotCount = 0;
static int dlsymSlotCount = 0;
static int attachedSoundCount = 0;
static int suppressedCustomSoundCount = 0;
static int hookedNotificationRequestCount = 0;

static void PKCHookFeedbackGenerators(void);
static void PKCHookNotificationRequest(void);
static void PKCLogDiagnostics(const char *stage);

static void PKCLog(NSString *fmt, ...) {
    va_list args;
    va_start(args, fmt);
    NSString *line = [[NSString alloc] initWithFormat:fmt arguments:args];
    va_end(args);
    NSLog(@"[PKCFocusVibe] %@", line);

    NSString *path = [NSHomeDirectory() stringByAppendingPathComponent:@"Documents/PKCFocusVibe.log"];
    NSString *entry = [NSString stringWithFormat:@"%@\n", line];
    pthread_mutex_lock(&PKCLogLock);
    @try {
        NSFileHandle *fh = [NSFileHandle fileHandleForWritingAtPath:path];
        if (!fh) {
            [[NSData data] writeToFile:path atomically:YES];
            fh = [NSFileHandle fileHandleForWritingAtPath:path];
        }
        if (fh) {
            [fh seekToEndOfFile];
            [fh writeData:[entry dataUsingEncoding:NSUTF8StringEncoding]];
            [fh closeFile];
        }
    } @catch (NSException *e) {
    }
    pthread_mutex_unlock(&PKCLogLock);
}

#pragma mark - 精确镜像识别（排除 tweak 自身）

static BOOL PKCIsSelfImage(const char *name) {
    return name && strstr(name, "libPKCFocusVibe") != NULL;
}

static BOOL PKCIsTargetImage(const char *name) {
    if (!name || PKCIsSelfImage(name)) return NO;
    return strstr(name, "PKCWeChatTools") != NULL;
}

// 判断地址是否位于任一 PKCWeChatTools 镜像的 __TEXT 段内；不缓存单个镜像，避免自身抢占
static BOOL PKCAddressInPKCImage(uintptr_t addr) {
    uint32_t count = _dyld_image_count();
    for (uint32_t i = 0; i < count; i++) {
        const char *name = _dyld_get_image_name(i);
        if (!PKCIsTargetImage(name)) continue;
        const struct mach_header_64 *mh =
            (const struct mach_header_64 *)_dyld_get_image_header(i);
        if (!mh || mh->magic != MH_MAGIC_64) continue;
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);
        uintptr_t p = (uintptr_t)mh + sizeof(struct mach_header_64);
        for (uint32_t j = 0; j < mh->ncmds; j++) {
            const struct load_command *lc = (const struct load_command *)p;
            if (lc->cmd == LC_SEGMENT_64) {
                const struct segment_command_64 *seg = (const struct segment_command_64 *)lc;
                if (strcmp(seg->segname, "__TEXT") == 0) {
                    uintptr_t start = (uintptr_t)(seg->vmaddr + slide);
                    uintptr_t end = start + (uintptr_t)seg->vmsize;
                    if (addr >= start && addr < end) return YES;
                    break;
                }
            }
            p += lc->cmdsize;
        }
    }
    return NO;
}

// 读取 iOS 专注模式状态（iOS 15+）。运行时 dlopen Intents，不硬链接。
static BOOL PKCIsFocused(void) {
    static Class centerCls = Nil;
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        dlopen("/System/Library/Frameworks/Intents.framework/Intents", RTLD_LAZY);
        centerCls = NSClassFromString(@"INFocusStatusCenter");
    });
    if (!centerCls) return NO;

    id center = [centerCls performSelector:@selector(defaultCenter)];
    if (!center) return NO;

    id status = [center performSelector:@selector(focusStatus)];
    BOOL focused = NO;
    id rawValue = nil;

    // INFocusStatus.isFocused 返回 NSNumber *，不能当 BOOL 标量接收
    if (status && [status respondsToSelector:@selector(isFocused)]) {
        rawValue = ((id (*)(id, SEL))objc_msgSend)(status, @selector(isFocused));
    }
    if (rawValue == nil && status) {
        for (NSString *key in @[@"isFocused", @"focused"]) {
            id v = [status valueForKey:key];
            if (v) { rawValue = v; break; }
        }
    }
    if ([rawValue isKindOfClass:[NSNumber class]]) {
        focused = ((NSNumber *)rawValue).boolValue;
    }
    return focused;
}

#pragma mark - Hook: AudioServices (统一抑制 PKC 自播通知音，震动仍按专注模式)

// 4095 = kSystemSoundID_Vibrate；>=4096 的 ThirdPartySystemSound 均为 PKC 自播通知音
static void PKCHookedPlaySound(uint32_t soundID) {
    if (soundID != 4095) {
        suppressedCustomSoundCount++;
        PKCLog(@"suppressed PKC custom system sound(%u) [system notification handles sound]", soundID);
        return;
    }
    if (PKCIsFocused()) { PKCLog(@"suppressed PlaySystemSound(4095)"); return; }
    if (origPlaySound) origPlaySound(soundID);
}

static void PKCHookedPlayAlertSound(uint32_t soundID) {
    if (soundID != 4095) {
        suppressedCustomSoundCount++;
        PKCLog(@"suppressed PKC custom alert sound(%u)", soundID);
        return;
    }
    if (PKCIsFocused()) { PKCLog(@"suppressed PlayAlertSound(4095)"); return; }
    if (origPlayAlertSound) origPlayAlertSound(soundID);
}

static void PKCHookedPlaySoundWithCompletion(uint32_t soundID, id completion) {
    void (^blk)(void) = (void (^)(void))completion;
    if (soundID != 4095) {
        suppressedCustomSoundCount++;
        PKCLog(@"suppressed PKC custom system sound with completion(%u)", soundID);
        if (blk) blk();
        return;
    }
    if (PKCIsFocused()) {
        PKCLog(@"suppressed PlaySystemSoundWithCompletion(4095)");
        if (blk) blk();
        return;
    }
    if (origPlaySoundWithCompletion) origPlaySoundWithCompletion(soundID, completion);
}

#pragma mark - Hook: dlsym (拦住 PKC 通过 dlopen(AudioToolbox) 动态取播放函数)

static void *PKCHookedDlsym(void *handle, const char *symbol) {
    void *result = origDlsym ? origDlsym(handle, symbol) : NULL;
    if (!symbol) return result;
    uintptr_t caller = (uintptr_t)__builtin_return_address(0);
    if (!PKCAddressInPKCImage(caller)) return result;

    if (strcmp(symbol, "AudioServicesPlaySystemSound") == 0) {
        PKCLog(@"dlsym intercepted AudioServicesPlaySystemSound from PKC");
        return (void *)&PKCHookedPlaySound;
    }
    if (strcmp(symbol, "AudioServicesPlayAlertSound") == 0) {
        PKCLog(@"dlsym intercepted AudioServicesPlayAlertSound from PKC");
        return (void *)&PKCHookedPlayAlertSound;
    }
    if (strcmp(symbol, "AudioServicesPlaySystemSoundWithCompletion") == 0) {
        PKCLog(@"dlsym intercepted AudioServicesPlaySystemSoundWithCompletion from PKC");
        return (void *)&PKCHookedPlaySoundWithCompletion;
    }
    return result;
}

#pragma mark - Hook: UNNotificationRequest (给 PKC 本地通知补系统默认提示音)

static id PKCHookedUNNotificationRequestInit(id self, SEL _cmd, id identifier, id content, id trigger) {
    uintptr_t caller = (uintptr_t)__builtin_return_address(0);
    BOOL fromPKC = PKCAddressInPKCImage(caller);
    if (fromPKC && content && [content respondsToSelector:@selector(setSound:)]) {
        id existing = nil;
        @try { existing = [content valueForKey:@"sound"]; } @catch (NSException *e) {}
        if (!existing) {
            Class soundCls = NSClassFromString(@"UNNotificationSound");
            id defSound = soundCls ? [soundCls performSelector:@selector(defaultSound)] : nil;
            if (defSound) {
                ((void (*)(id, SEL, id))objc_msgSend)(content, @selector(setSound:), defSound);
                attachedSoundCount++;
                PKCLog(@"attached UNNotificationSound.defaultSound to PKC notification %@", identifier);
            } else {
                PKCLog(@"UNNotificationSound.defaultSound unavailable");
            }
        }
    }
    if (origNotificationRequestInit) {
        return ((id (*)(id, SEL, id, id, id))origNotificationRequestInit)(self, _cmd, identifier, content, trigger);
    }
    return nil;
}

static void PKCHookNotificationRequest(void) {
    if (origNotificationRequestInit) return;
    // v8 致命点：constructor 时 UserNotifications.framework 未加载，NSClassFromString 返回 Nil
    dlopen("/System/Library/Frameworks/UserNotifications.framework/UserNotifications", RTLD_NOW);
    Class cls = NSClassFromString(@"UNNotificationRequest");
    if (!cls) { PKCLog(@"UNNotificationRequest class not available yet"); return; }
    SEL sel = sel_registerName("initWithIdentifier:content:trigger:");
    Method m = class_getInstanceMethod(cls, sel);
    if (!m) { PKCLog(@"UNNotificationRequest selector not found"); return; }
    IMP orig = method_getImplementation(m);
    if (orig == (IMP)PKCHookedUNNotificationRequestInit) return;
    if (class_addMethod(cls, sel, (IMP)PKCHookedUNNotificationRequestInit, method_getTypeEncoding(m))) {
        origNotificationRequestInit = orig;
    } else {
        origNotificationRequestInit = method_setImplementation(m, (IMP)PKCHookedUNNotificationRequestInit);
    }
    if (origNotificationRequestInit) {
        hookedNotificationRequestCount++;
        PKCLog(@"hooked UNNotificationRequest.initWithIdentifier:content:trigger:");
    }
}

#pragma mark - dyld stub patch (全镜像重绑 _dlsym + PKC 的 _AudioServices*)

static void PKCReplaceSlotIfMatch(uintptr_t *slot, const struct nlist_64 *symtab,
                                  const char *strtab, const uint32_t *indirectSymtab,
                                  uint32_t indirectStart, uint32_t slotIndex,
                                  const char *imageName, BOOL isTargetImage) {
    uint32_t nsym = indirectSymtab[indirectStart + slotIndex];
    if (nsym == INDIRECT_SYMBOL_LOCAL || nsym == INDIRECT_SYMBOL_ABS) return;
    if (nsym > 0x00FFFFFF) return;
    const char *name = strtab + symtab[nsym].n_un.n_strx;
    uintptr_t replacement = 0;
    BOOL isDlsym = NO;
    if (strcmp(name, "_dlsym") == 0) { replacement = (uintptr_t)&PKCHookedDlsym; isDlsym = YES; }
    else if (isTargetImage) {
        if (strcmp(name, "_AudioServicesPlaySystemSound") == 0) replacement = (uintptr_t)&PKCHookedPlaySound;
        else if (strcmp(name, "_AudioServicesPlayAlertSound") == 0) replacement = (uintptr_t)&PKCHookedPlayAlertSound;
        else if (strcmp(name, "_AudioServicesPlaySystemSoundWithCompletion") == 0) replacement = (uintptr_t)&PKCHookedPlaySoundWithCompletion;
        else return;
    } else return;

    if (*slot == replacement) return;  // 已 patch，避免重复计数
    long pageSize = sysconf(_SC_PAGESIZE);
    uintptr_t pageStart = ((uintptr_t)slot) & ~((uintptr_t)pageSize - 1);
    if (mprotect((void *)pageStart, (size_t)pageSize, PROT_READ | PROT_WRITE) != 0) {
        PKCLog(@"mprotect failed at %p", (void *)pageStart);
        return;
    }
    *slot = replacement;
    if (isDlsym) dlsymSlotCount++; else patchedSlotCount++;
    if (isDlsym) {
        // 全镜像 _dlsym 很多，只记录来自 PKC 或前若干条，避免刷屏
        if (isTargetImage || dlsymSlotCount <= 6) {
            PKCLog(@"patched %s in %s at %p", name, imageName, (void *)slot);
        }
    } else {
        PKCLog(@"patched %s in %s at %p", name, imageName, (void *)slot);
    }
}

static void PKCPatchImage(const struct mach_header_64 *header, intptr_t slide,
                          const char *imageName, BOOL isTargetImage) {
    if (!header || header->magic != MH_MAGIC_64) return;
    const struct symtab_command *symtabCmd = NULL;
    const struct dysymtab_command *dysymtabCmd = NULL;
    const struct segment_command_64 *linkeditSeg = NULL;
    uintptr_t addr = (uintptr_t)header + sizeof(struct mach_header_64);
    for (uint32_t j = 0; j < header->ncmds; j++) {
        const struct load_command *lc = (const struct load_command *)addr;
        if (lc->cmd == LC_SYMTAB) symtabCmd = (const struct symtab_command *)lc;
        else if (lc->cmd == LC_DYSYMTAB) dysymtabCmd = (const struct dysymtab_command *)lc;
        else if (lc->cmd == LC_SEGMENT_64) {
            const struct segment_command_64 *seg = (const struct segment_command_64 *)lc;
            if (strcmp(seg->segname, "__LINKEDIT") == 0) linkeditSeg = seg;
        }
        addr += lc->cmdsize;
    }
    if (!symtabCmd || !dysymtabCmd || !linkeditSeg) return;

    uintptr_t linkeditBase = (uintptr_t)slide + linkeditSeg->vmaddr - linkeditSeg->fileoff;
    const struct nlist_64 *symtab = (const struct nlist_64 *)(linkeditBase + symtabCmd->symoff);
    const char *strtab = (const char *)(linkeditBase + symtabCmd->stroff);
    const uint32_t *indirectSymtab = (const uint32_t *)(linkeditBase + dysymtabCmd->indirectsymoff);

    addr = (uintptr_t)header + sizeof(struct mach_header_64);
    for (uint32_t j = 0; j < header->ncmds; j++) {
        const struct load_command *lc = (const struct load_command *)addr;
        if (lc->cmd == LC_SEGMENT_64) {
            const struct segment_command_64 *seg = (const struct segment_command_64 *)lc;
            const struct section_64 *sects = (const struct section_64 *)(seg + 1);
            for (uint32_t k = 0; k < seg->nsects; k++) {
                const struct section_64 *s = &sects[k];
                uint8_t type = s->flags & SECTION_TYPE;
                if (type == S_LAZY_SYMBOL_POINTERS || type == S_NON_LAZY_SYMBOL_POINTERS) {
                    uintptr_t *slots = (uintptr_t *)(uintptr_t)(s->addr + slide);
                    uint32_t n = (uint32_t)(s->size / sizeof(uintptr_t));
                    for (uint32_t m = 0; m < n; m++) {
                        PKCReplaceSlotIfMatch(&slots[m], symtab, strtab, indirectSymtab,
                                              s->reserved1, m, imageName, isTargetImage);
                    }
                }
            }
        }
        addr += lc->cmdsize;
    }
}

// 只 patch PKC 镜像自身的槽位：它调 dlsym / AudioServices 必然经过自己的 stub；
// 系统库位于 dyld shared cache，mprotect 写只读页可能失败且无必要。
static void PKCScanAllImages(void) {
    static int loggedImages = 0;
    uint32_t imageCount = _dyld_image_count();
    for (uint32_t i = 0; i < imageCount; i++) {
        const char *imageName = _dyld_get_image_name(i);
        if (!PKCIsTargetImage(imageName)) continue;
        if (loggedImages < 4) { PKCLog(@"found image: %s", imageName); loggedImages++; }
        PKCPatchImage((const struct mach_header_64 *)_dyld_get_image_header(i),
                      _dyld_get_image_vmaddr_slide(i), imageName, YES);
    }
}

static void PKCDyldImageCallback(const struct mach_header *mh, intptr_t slide) {
    (void)slide;
    // 只检查当前新加载的镜像，避免对每个镜像回调都全量扫描（O(n^2)）
    uint32_t imageCount = _dyld_image_count();
    for (uint32_t i = 0; i < imageCount; i++) {
        if (_dyld_get_image_header(i) != mh) continue;
        const char *name = _dyld_get_image_name(i);
        if (!PKCIsTargetImage(name)) break;
        PKCPatchImage((const struct mach_header_64 *)mh, slide, name, YES);
        break;
    }
    PKCHookFeedbackGenerators();
    PKCHookNotificationRequest();
}

#pragma mark - Hook: Taptic Engine (震动跟专注模式同步)

static void PKCHookedImpactOccurred(id self, SEL _cmd) {
    uintptr_t caller = (uintptr_t)__builtin_return_address(0);
    if (PKCAddressInPKCImage(caller) && PKCIsFocused()) {
        PKCLog(@"suppressed PKC impactOccurred");
        return;
    }
    if (origImpactOccurred) ((void (*)(id, SEL))origImpactOccurred)(self, _cmd);
}

static void PKCHookedImpactWithIntensity(id self, SEL _cmd, double intensity) {
    uintptr_t caller = (uintptr_t)__builtin_return_address(0);
    if (PKCAddressInPKCImage(caller) && PKCIsFocused()) {
        PKCLog(@"suppressed PKC impactOccurredWithIntensity: %.2f", intensity);
        return;
    }
    if (origImpactWithIntensity) ((void (*)(id, SEL, double))origImpactWithIntensity)(self, _cmd, intensity);
}

static void PKCHookedNotificationOccurred(id self, SEL _cmd, NSInteger type) {
    uintptr_t caller = (uintptr_t)__builtin_return_address(0);
    if (PKCAddressInPKCImage(caller) && PKCIsFocused()) {
        PKCLog(@"suppressed PKC notificationOccurred: %ld", (long)type);
        return;
    }
    if (origNotificationOccurred) ((void (*)(id, SEL, NSInteger))origNotificationOccurred)(self, _cmd, type);
}

// 在目标类自身加覆盖实现，避免 method_setImplementation 误改父类实现
static IMP PKCSwizzleInstanceMethod(Class cls, SEL sel, IMP replacement) {
    if (!cls || !sel) return NULL;
    Method m = class_getInstanceMethod(cls, sel);
    if (!m) return NULL;
    IMP orig = method_getImplementation(m);
    if (orig == replacement) return orig;
    if (class_addMethod(cls, sel, replacement, method_getTypeEncoding(m))) {
        return orig;
    }
    return method_setImplementation(m, replacement);
}

static void PKCHookFeedbackGenerators(void) {
    Class impactCls = NSClassFromString(@"UIImpactFeedbackGenerator");
    if (impactCls) {
        SEL s1 = sel_registerName("impactOccurred");
        if (!origImpactOccurred) {
            origImpactOccurred = PKCSwizzleInstanceMethod(impactCls, s1, (IMP)PKCHookedImpactOccurred);
            if (origImpactOccurred) PKCLog(@"hooked UIImpactFeedbackGenerator.impactOccurred");
        }
        SEL s2 = sel_registerName("impactOccurredWithIntensity:");
        if (!origImpactWithIntensity) {
            origImpactWithIntensity = PKCSwizzleInstanceMethod(impactCls, s2, (IMP)PKCHookedImpactWithIntensity);
            if (origImpactWithIntensity) PKCLog(@"hooked UIImpactFeedbackGenerator.impactOccurredWithIntensity:");
        }
    }

    Class notifCls = NSClassFromString(@"UINotificationFeedbackGenerator");
    if (notifCls) {
        SEL s3 = sel_registerName("notificationOccurred:");
        if (!origNotificationOccurred) {
            origNotificationOccurred = PKCSwizzleInstanceMethod(notifCls, s3, (IMP)PKCHookedNotificationOccurred);
            if (origNotificationOccurred) PKCLog(@"hooked UINotificationFeedbackGenerator.notificationOccurred:");
        }
    }
}

static void PKCEnsureFocusAuthorization(void) {
    dlopen("/System/Library/Frameworks/Intents.framework/Intents", RTLD_LAZY);
    Class centerCls = NSClassFromString(@"INFocusStatusCenter");
    if (!centerCls) return;
    id center = [centerCls performSelector:@selector(defaultCenter)];
    if (!center) return;
    NSNumber *auth = [center valueForKey:@"authorizationStatus"];
    PKCLog(@"initial focus auth status = %@", auth);
    if (auth && auth.integerValue == 0) {
        SEL sel = @selector(requestAuthorizationWithCompletionHandler:);
        if ([center respondsToSelector:sel]) {
            void (*sendAuth)(id, SEL, void (^)(NSInteger)) =
                (void (*)(id, SEL, void (^)(NSInteger)))objc_msgSend;
            sendAuth(center, sel, ^(NSInteger status) {
                PKCLog(@"focus auth result status=%ld", (long)status);
            });
        }
    }
}

static void PKCLogDiagnostics(const char *stage) {
    NSInteger state = -1;
    Class appCls = NSClassFromString(@"UIApplication");
    if (appCls) {
        id app = ((id (*)(id, SEL))objc_msgSend)((id)appCls, sel_registerName("sharedApplication"));
        if (app && [app respondsToSelector:@selector(applicationState)]) {
            state = (NSInteger)((NSInteger (*)(id, SEL))objc_msgSend)(app, @selector(applicationState));
        }
    }
    PKCLog(@"diag %s: appState=%ld focused=%d slots=%d dlsymSlots=%d notifHook=%d sounds=%d suppressed=%d",
           stage, (long)state, (int)PKCIsFocused(), patchedSlotCount, dlsymSlotCount,
           hookedNotificationRequestCount, attachedSoundCount, suppressedCustomSoundCount);
}

__attribute__((constructor)) static void PKCTweakInit(void) {
    // 必须在重绑定 _dlsym 之前保存真实函数指针
    origDlsym = (PKCDlsymFn)dlsym(RTLD_DEFAULT, "dlsym");
    origPlaySound = (PKCPlaySoundFn)dlsym(RTLD_DEFAULT, "AudioServicesPlaySystemSound");
    origPlayAlertSound = (PKCPlaySoundFn)dlsym(RTLD_DEFAULT, "AudioServicesPlayAlertSound");
    origPlaySoundWithCompletion = (PKCPlaySoundCompletionFn)dlsym(RTLD_DEFAULT, "AudioServicesPlaySystemSoundWithCompletion");
    PKCLog(@"init v9: dlsym=%p Sound=%p Alert=%p WithCompletion=%p",
           (void *)origDlsym, (void *)origPlaySound,
           (void *)origPlayAlertSound, (void *)origPlaySoundWithCompletion);

    PKCEnsureFocusAuthorization();
    _dyld_register_func_for_add_image(PKCDyldImageCallback);
    PKCHookFeedbackGenerators();
    PKCHookNotificationRequest();
    PKCScanAllImages();
    PKCLog(@"init done, slots=%d dlsymSlots=%d notifHook=%d",
           patchedSlotCount, dlsymSlotCount, hookedNotificationRequestCount);
    PKCLogDiagnostics("init");

    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(2 * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        PKCHookFeedbackGenerators();
        PKCHookNotificationRequest();
        PKCScanAllImages();
        PKCLog(@"delayed 2s rescan, slots=%d dlsymSlots=%d notifHook=%d",
               patchedSlotCount, dlsymSlotCount, hookedNotificationRequestCount);
        PKCLogDiagnostics("2s");
    });
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(8 * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        PKCHookFeedbackGenerators();
        PKCHookNotificationRequest();
        PKCScanAllImages();
        PKCLog(@"delayed 8s rescan, slots=%d dlsymSlots=%d notifHook=%d",
               patchedSlotCount, dlsymSlotCount, hookedNotificationRequestCount);
        PKCLogDiagnostics("8s");
    });
    // 防 dyld lazy bind 后续还原 GOT：首分钟每 2s 重扫，之后每 15s 重扫
    __block int tick = 0;
    dispatch_source_t timer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_main_queue());
    dispatch_source_set_timer(timer, dispatch_time(DISPATCH_TIME_NOW, (int64_t)(3 * NSEC_PER_SEC)),
                              (uint64_t)(2 * NSEC_PER_SEC), (uint64_t)(1 * NSEC_PER_SEC));
    dispatch_source_set_event_handler(timer, ^{
        tick++;
        int beforeDlsym = dlsymSlotCount, beforeSlots = patchedSlotCount;
        PKCHookNotificationRequest();
        PKCScanAllImages();
        if (dlsymSlotCount != beforeDlsym || patchedSlotCount != beforeSlots || tick <= 3 || (tick % 10 == 0)) {
            PKCLog(@"timer rescan #%d: slots=%d dlsymSlots=%d notifHook=%d sounds=%d suppressed=%d",
                   tick, patchedSlotCount, dlsymSlotCount, hookedNotificationRequestCount,
                   attachedSoundCount, suppressedCustomSoundCount);
        }
        if (tick >= 30) {
            dispatch_source_set_timer(timer, dispatch_time(DISPATCH_TIME_NOW, (int64_t)(15 * NSEC_PER_SEC)),
                                      (uint64_t)(15 * NSEC_PER_SEC), (uint64_t)(1 * NSEC_PER_SEC));
        }
    });
    dispatch_resume(timer);
}
