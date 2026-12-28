// PKCFocusVibe.m (v6)
// 目标行为（按用户实测图定义）：
//   侧边响铃/静音开关 = 静音模式 开 -> 收到消息不响 PKC 通知音（震动照常，符合 iOS 静音语义）
//   侧边响铃/静音开关 = 铃声     -> 收到消息有 PKC 通知音
//   专注/免打扰 开              -> 不震动、不响 PKC 提示音
//
// v6 关键改进（相对 v5）：
//   1. 新增 PKCIsSystemSilent()：复用 PKC 自带单例的 isSilentMode 判定（PKC 音频管理类
//      RHHksrbwudqmimconvegyqj 的 +shared / -isSilentMode），让通知音跟随系统响铃/静音开关。
//      这解决「通知声与苹果侧边键不同步、时灵时不灵」——PKC 用 AVAudioSessionCategoryPlayback
//      （不受静音键管）播放系统音效文件，需由 tweak 显式门控。
//   2. 不改 AVAudioSession category：PKC 的 playBlankAudio 依赖 Playback 类别做后台保活，
//      改类别会破坏后台，因此只在音频入口做播放门控；playBlankAudio 不受静音门控影响。
//   3. 沿用 v5：只 hook PKC 镜像内类自身实现的音频入口；Taptic hook 带调用者地址校验；
//      isFocused 用 NSNumber * 接收再 boolValue。
// 零外部依赖：不硬链接 UIKit / Intents / AVFoundation，运行时 NSClassFromString + dlsym。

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

static PKCPlaySoundFn origPlaySound = NULL;
static PKCPlaySoundFn origPlayAlertSound = NULL;
static PKCPlaySoundCompletionFn origPlaySoundWithCompletion = NULL;

static IMP origImpactOccurred = NULL;
static IMP origImpactWithIntensity = NULL;
static IMP origNotificationOccurred = NULL;

static IMP origPKCPlayAudioTitleBody = NULL;
static IMP origPKCPlayAudioForPath = NULL;
static IMP origPKCPlayAudioForResource = NULL;
static IMP origPKCPlayBlankAudio = NULL;

static pthread_mutex_t PKCLogLock = PTHREAD_MUTEX_INITIALIZER;
static int patchedSlotCount = 0;

static void PKCHookFeedbackGenerators(void);
static void PKCHookPKCAudioMethods(void);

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

// PKC 镜像 __TEXT 范围缓存：slide 在进程生命周期内不变；镜像变动时由 dyld 回调清零重算
static uintptr_t pkcTextStart = 0;
static uintptr_t pkcTextEnd = 0;

static void PKCClearImageCache(void) {
    pkcTextStart = 0;
    pkcTextEnd = 0;
}

// 判断地址是否位于 PKCWeChatTools 镜像的 __TEXT 段内（用于把 hook 影响面限制在 PKC 插件）
static BOOL PKCAddressInPKCImage(uintptr_t addr) {
    if (pkcTextStart == 0) {
        uint32_t count = _dyld_image_count();
        for (uint32_t i = 0; i < count; i++) {
            const char *name = _dyld_get_image_name(i);
            if (!name) continue;
            if (!strstr(name, "PKC") && !strstr(name, "WeChatTools")) continue;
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
                        pkcTextStart = (uintptr_t)(seg->vmaddr + slide);
                        pkcTextEnd = pkcTextStart + (uintptr_t)seg->vmsize;
                        break;
                    }
                }
                p += lc->cmdsize;
            }
            if (pkcTextStart != 0) break;
        }
    }
    if (pkcTextStart == 0) return NO;  // PKC 镜像尚未加载，此次不拦截
    return (addr >= pkcTextStart && addr < pkcTextEnd);
}

// 读取 iOS 专注模式状态（iOS 15+）。运行时 dlopen Intents，不硬链接。
static BOOL PKCIsFocused(void) {
    static Class centerCls = Nil;
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        dlopen("/System/Library/Frameworks/Intents.framework/Intents", RTLD_LAZY);
        centerCls = NSClassFromString(@"INFocusStatusCenter");
    });
    if (!centerCls) { PKCLog(@"INFocusStatusCenter class not found"); return NO; }

    id center = [centerCls performSelector:@selector(defaultCenter)];
    if (!center) return NO;

    id status = [center performSelector:@selector(focusStatus)];
    BOOL focused = NO;
    id rawValue = nil;

    // 注意：INFocusStatus.isFocused 返回 NSNumber * (BOOL 包装对象)，不能当 BOOL 标量接收，
    // 否则 arm64 上非空对象指针会被当成 YES，导致永远判定为专注模式。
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
    NSNumber *auth = [center valueForKey:@"authorizationStatus"];
    PKCLog(@"focus check: auth=%@ isFocused=%d raw=%@", auth, (int)focused, rawValue);
    return focused;
}

#pragma mark - 系统响铃/静音开关（复用 PKC 自带 isSilentMode 判定）

// 找到 PKC 镜像内实现了 -isSilentMode 且有 +shared/+sharedInstance 的音频管理类
static Class PKCSilentModeClass(void) {
    static Class cached = Nil;
    if (cached) return cached;
    int count = objc_getClassList(NULL, 0);
    if (count <= 0) return Nil;
    Class *classes = (Class *)calloc((size_t)count, sizeof(Class));
    if (!classes) return Nil;
    objc_getClassList(classes, count);
    for (int i = 0; i < count; i++) {
        Class cls = classes[i];
        const char *img = class_getImageName(cls);
        if (!img || (!strstr(img, "PKC") && !strstr(img, "WeChatTools"))) continue;
        if (!class_getInstanceMethod(cls, sel_registerName("isSilentMode"))) continue;
        if (!class_getClassMethod(cls, sel_registerName("shared")) &&
            !class_getClassMethod(cls, sel_registerName("sharedInstance"))) continue;
        cached = cls;
        break;
    }
    free(classes);
    if (cached) PKCLog(@"silent mode class: %s", class_getName(cached));
    return cached;
}

static BOOL PKCIsSystemSilent(void) {
    static id shared = nil;
    Class cls = PKCSilentModeClass();
    if (!cls) return NO;
    if (!shared) {
        SEL s = sel_registerName("shared");
        if (!class_getClassMethod(cls, s)) s = sel_registerName("sharedInstance");
        shared = ((id (*)(id, SEL))objc_msgSend)((id)cls, s);
    }
    if (!shared) return NO;
    // isSilentMode 可能返回 BOOL 标量或 NSNumber *，兼容两种以避免 arm64 误判
    uintptr_t raw = (uintptr_t)((id (*)(id, SEL))objc_msgSend)(shared, sel_registerName("isSilentMode"));
    BOOL silent = NO;
    if (raw <= 1) {
        silent = (BOOL)raw;
    } else {
        id obj = (id)raw;
        if ([obj isKindOfClass:[NSNumber class]]) silent = ((NSNumber *)obj).boolValue;
    }
    PKCLog(@"silent mode check: %d raw=%p", (int)silent, (void *)raw);
    return silent;
}

// 通知音门控：专注/免打扰 或 侧边静音键静音 时都不播放
static BOOL PKCShouldSuppressSound(void) {
    if (PKCIsFocused()) return YES;
    if (PKCIsSystemSilent()) return YES;
    return NO;
}

#pragma mark - Hook: AudioServices (PKC 提示音/系统震动)

static void PKCHookedPlaySound(uint32_t soundID) {
    if (PKCIsFocused()) { PKCLog(@"suppressed PlaySystemSound(%u)", soundID); return; }
    if (origPlaySound) origPlaySound(soundID);
}

static void PKCHookedPlayAlertSound(uint32_t soundID) {
    if (PKCIsFocused()) { PKCLog(@"suppressed PlayAlertSound(%u)", soundID); return; }
    if (origPlayAlertSound) origPlayAlertSound(soundID);
}

static void PKCHookedPlaySoundWithCompletion(uint32_t soundID, id completion) {
    if (PKCIsFocused()) {
        PKCLog(@"suppressed PlaySystemSoundWithCompletion(%u)", soundID);
        if (completion) { void (^blk)(void) = (void (^)(void))completion; blk(); }
        return;
    }
    if (origPlaySoundWithCompletion) origPlaySoundWithCompletion(soundID, completion);
}

static void PKCReplaceSlotIfMatch(uintptr_t *slot, const struct nlist_64 *symtab,
                                  const char *strtab, const uint32_t *indirectSymtab,
                                  uint32_t indirectStart, uint32_t slotIndex,
                                  const char *imageName) {
    uint32_t nsym = indirectSymtab[indirectStart + slotIndex];
    if (nsym == INDIRECT_SYMBOL_LOCAL || nsym == INDIRECT_SYMBOL_ABS) return;
    if (nsym > 0x00FFFFFF) return;
    const char *name = strtab + symtab[nsym].n_un.n_strx;
    uintptr_t replacement = 0;
    if (strcmp(name, "_AudioServicesPlaySystemSound") == 0) replacement = (uintptr_t)&PKCHookedPlaySound;
    else if (strcmp(name, "_AudioServicesPlayAlertSound") == 0) replacement = (uintptr_t)&PKCHookedPlayAlertSound;
    else if (strcmp(name, "_AudioServicesPlaySystemSoundWithCompletion") == 0) replacement = (uintptr_t)&PKCHookedPlaySoundWithCompletion;
    else return;

    long pageSize = sysconf(_SC_PAGESIZE);
    uintptr_t pageStart = ((uintptr_t)slot) & ~((uintptr_t)pageSize - 1);
    if (mprotect((void *)pageStart, (size_t)pageSize, PROT_READ | PROT_WRITE) != 0) {
        PKCLog(@"mprotect failed at %p", (void *)pageStart);
        return;
    }
    if (*slot == replacement) return;  // 已 patch，避免重复计数
    *slot = replacement;
    patchedSlotCount++;
    PKCLog(@"patched %s in %s at %p", name, imageName, (void *)slot);
}

static void PKCPatchImage(const struct mach_header_64 *header, intptr_t slide, const char *imageName) {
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
                                              s->reserved1, m, imageName);
                    }
                }
            }
        }
        addr += lc->cmdsize;
    }
}

static void PKCScanAllImages(void) {
    uint32_t imageCount = _dyld_image_count();
    for (uint32_t i = 0; i < imageCount; i++) {
        const char *imageName = _dyld_get_image_name(i);
        if (!imageName) continue;
        if (strstr(imageName, "PKC") || strstr(imageName, "WeChatTools")) {
            PKCLog(@"found image: %s", imageName);
            PKCPatchImage((const struct mach_header_64 *)_dyld_get_image_header(i),
                          _dyld_get_image_vmaddr_slide(i), imageName);
        }
    }
}

static void PKCDyldImageCallback(const struct mach_header *mh, intptr_t slide) {
    (void)mh; (void)slide;
    PKCClearImageCache();
    PKCScanAllImages();
    PKCHookFeedbackGenerators();
    PKCHookPKCAudioMethods();
}

#pragma mark - Hook: Taptic Engine (PKC 真正的震动来源)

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

#pragma mark - Hook: PKC 自有音频入口（仅限 PKC 镜像内类，不碰系统 AVAudioPlayer）

// arm64 ABI：以 id 返回可兼容原方法 void / BOOL / id 返回，x0 原样透传。
static id PKCHookedPlayAudioTitleBody(id self, SEL _cmd, id a1, id a2, id a3) {
    if (PKCShouldSuppressSound()) { PKCLog(@"suppressed PKC playAudio:title:body:"); return nil; }
    if (origPKCPlayAudioTitleBody) {
        return ((id (*)(id, SEL, id, id, id))origPKCPlayAudioTitleBody)(self, _cmd, a1, a2, a3);
    }
    return nil;
}

static id PKCHookedPlayAudioForPath(id self, SEL _cmd, id a1) {
    if (PKCShouldSuppressSound()) { PKCLog(@"suppressed PKC playAudioForPath:"); return nil; }
    if (origPKCPlayAudioForPath) {
        return ((id (*)(id, SEL, id))origPKCPlayAudioForPath)(self, _cmd, a1);
    }
    return nil;
}

static id PKCHookedPlayAudioForResource(id self, SEL _cmd, id a1) {
    if (PKCShouldSuppressSound()) { PKCLog(@"suppressed PKC playAudioForResource:"); return nil; }
    if (origPKCPlayAudioForResource) {
        return ((id (*)(id, SEL, id))origPKCPlayAudioForResource)(self, _cmd, a1);
    }
    return nil;
}

// playBlankAudio 是后台保活用的空白音频，无声音；只按专注模式抑制，避免破坏后台
static id PKCHookedPlayBlankAudio(id self, SEL _cmd) {
    if (PKCIsFocused()) { PKCLog(@"suppressed PKC playBlankAudio"); return nil; }
    if (origPKCPlayBlankAudio) {
        return ((id (*)(id, SEL))origPKCPlayBlankAudio)(self, _cmd);
    }
    return nil;
}

static void PKCHookPKCMethodOnClass(Class cls, const char *selName, IMP replacement, IMP *outOrig) {
    if (!cls || !outOrig || *outOrig) return;
    SEL sel = sel_registerName(selName);
    // 仅 hook 该类自身实现的方法，避免误改父类
    unsigned int count = 0;
    Method *list = class_copyMethodList(cls, &count);
    BOOL own = NO;
    for (unsigned int i = 0; i < count; i++) {
        if (method_getName(list[i]) == sel) { own = YES; break; }
    }
    free(list);
    if (!own) return;
    Method m = class_getInstanceMethod(cls, sel);
    IMP orig = method_getImplementation(m);
    if (orig == replacement) return;
    *outOrig = method_setImplementation(m, replacement);
    PKCLog(@"hooked PKC %s on %s", selName, class_getName(cls));
}

static void PKCHookPKCAudioMethods(void) {
    if (origPKCPlayAudioTitleBody && origPKCPlayAudioForPath &&
        origPKCPlayAudioForResource && origPKCPlayBlankAudio) return;
    int count = objc_getClassList(NULL, 0);
    if (count <= 0) return;
    Class *classes = (Class *)calloc((size_t)count, sizeof(Class));
    if (!classes) return;
    objc_getClassList(classes, count);
    for (int i = 0; i < count; i++) {
        Class cls = classes[i];
        const char *img = class_getImageName(cls);
        if (!img || (!strstr(img, "PKC") && !strstr(img, "WeChatTools"))) continue;
        PKCHookPKCMethodOnClass(cls, "playAudio:title:body:", (IMP)PKCHookedPlayAudioTitleBody, &origPKCPlayAudioTitleBody);
        PKCHookPKCMethodOnClass(cls, "playAudioForPath:", (IMP)PKCHookedPlayAudioForPath, &origPKCPlayAudioForPath);
        PKCHookPKCMethodOnClass(cls, "playAudioForResource:", (IMP)PKCHookedPlayAudioForResource, &origPKCPlayAudioForResource);
        PKCHookPKCMethodOnClass(cls, "playBlankAudio", (IMP)PKCHookedPlayBlankAudio, &origPKCPlayBlankAudio);
    }
    free(classes);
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
    } else {
        PKCLog(@"UIImpactFeedbackGenerator class not available yet");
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

__attribute__((constructor)) static void PKCTweakInit(void) {
    origPlaySound = (PKCPlaySoundFn)dlsym(RTLD_DEFAULT, "AudioServicesPlaySystemSound");
    origPlayAlertSound = (PKCPlaySoundFn)dlsym(RTLD_DEFAULT, "AudioServicesPlayAlertSound");
    origPlaySoundWithCompletion = (PKCPlaySoundCompletionFn)dlsym(RTLD_DEFAULT, "AudioServicesPlaySystemSoundWithCompletion");
    PKCLog(@"init: Sound=%p Alert=%p WithCompletion=%p", (void *)origPlaySound,
           (void *)origPlayAlertSound, (void *)origPlaySoundWithCompletion);

    PKCEnsureFocusAuthorization();
    // 公开 API：注册镜像加载回调，并对已加载镜像立即回调一次
    _dyld_register_func_for_add_image(PKCDyldImageCallback);
    PKCHookFeedbackGenerators();
    PKCHookPKCAudioMethods();
    PKCScanAllImages();
    PKCLog(@"init done, slots patched = %d", patchedSlotCount);

    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(2 * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        PKCHookFeedbackGenerators();
        PKCHookPKCAudioMethods();
        PKCScanAllImages();
        PKCLog(@"delayed 2s rescan, slots patched = %d", patchedSlotCount);
    });
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(8 * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        PKCHookFeedbackGenerators();
        PKCHookPKCAudioMethods();
        PKCScanAllImages();
        PKCLog(@"delayed 8s rescan, slots patched = %d", patchedSlotCount);
    });
}
