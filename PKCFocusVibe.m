// PKCFocusVibe.m
// 让 PKCWeChatTools 的「启用震动提醒」跟随 iOS 专注模式 / 免打扰：
//   未开免打扰 -> 正常震动 + 通知
//   已开免打扰 -> 不震动（通知本身由 iOS 静默）
//
// 实现方式：只重写 PKCWeChatTools_*.dylib 自己的 __la_symbol_ptr 中
// _AudioServicesPlaySystemSound 这一项，不全局 fishhook，
// 微信主程序与其他插件的震动调用完全不受影响。
// 零外部依赖：不需要 Cydia Substrate / Theos 运行时，只需 Foundation。

#import <Foundation/Foundation.h>
#import <mach-o/dyld.h>
#import <mach-o/loader.h>
#import <mach-o/nlist.h>
#import <dlfcn.h>
#import <objc/message.h>
#import <sys/mman.h>
#import <unistd.h>
#import <string.h>
#import <stdint.h>

typedef uint32_t PKCSystemSoundID;
typedef void (*PKCPlaySoundFn)(PKCSystemSoundID);

static PKCPlaySoundFn origPlaySound = NULL;
static int patchedSlotCount = 0;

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
    if (!status) return NO;

    // 兼容 isFocused / focused 两种 KVC 键
    for (NSString *key in @[@"isFocused", @"focused"]) {
        id value = [status valueForKey:key];
        if ([value isKindOfClass:[NSNumber class]]) {
            return ((NSNumber *)value).boolValue;
        }
    }
    return NO;
}

static void PKCHookedPlaySound(PKCSystemSoundID inSystemSoundID) {
    if (PKCIsFocused()) {
        return;  // 免打扰开启：吞掉 PKC 的独立震动/音效
    }
    if (origPlaySound) {
        origPlaySound(inSystemSoundID);
    }
}

static void PKCReplaceSlotIfMatch(uintptr_t *slot,
                                  const struct nlist_64 *symtab,
                                  const char *strtab,
                                  const uint32_t *indirectSymtab,
                                  uint32_t indirectStart,
                                  uint32_t slotIndex) {
    uint32_t nsym = indirectSymtab[indirectStart + slotIndex];
    if (nsym == INDIRECT_SYMBOL_LOCAL || nsym == INDIRECT_SYMBOL_ABS) return;
    if (nsym > 0x00FFFFFF) return;

    const char *name = strtab + symtab[nsym].n_un.n_strx;
    if (strcmp(name, "_AudioServicesPlaySystemSound") != 0) return;

    long pageSize = sysconf(_SC_PAGESIZE);
    uintptr_t pageStart = ((uintptr_t)slot) & ~((uintptr_t)pageSize - 1);
    if (mprotect((void *)pageStart, (size_t)pageSize, PROT_READ | PROT_WRITE) != 0) {
        NSLog(@"[PKCFocusVibe] mprotect failed at %p", (void *)pageStart);
        return;
    }
    *slot = (uintptr_t)&PKCHookedPlaySound;
    patchedSlotCount++;
    NSLog(@"[PKCFocusVibe] patched PKC AudioServicesPlaySystemSound slot at %p", (void *)slot);
}

static void PKCPatchPKC(void) {
    uint32_t imageCount = _dyld_image_count();
    for (uint32_t i = 0; i < imageCount; i++) {
        const char *imageName = _dyld_get_image_name(i);
        if (!imageName || !strstr(imageName, "PKCWeChatTools")) continue;

        const struct mach_header_64 *header =
            (const struct mach_header_64 *)_dyld_get_image_header(i);
        intptr_t slide = _dyld_get_image_vmaddr_slide(i);
        if (!header || header->magic != MH_MAGIC_64) continue;

        const struct symtab_command *symtabCmd = NULL;
        const struct dysymtab_command *dysymtabCmd = NULL;
        const struct segment_command_64 *linkeditSeg = NULL;

        uintptr_t addr = (uintptr_t)header + sizeof(struct mach_header_64);
        for (uint32_t j = 0; j < header->ncmds; j++) {
            const struct load_command *lc = (const struct load_command *)addr;
            if (lc->cmd == LC_SYMTAB) {
                symtabCmd = (const struct symtab_command *)lc;
            } else if (lc->cmd == LC_DYSYMTAB) {
                dysymtabCmd = (const struct dysymtab_command *)lc;
            } else if (lc->cmd == LC_SEGMENT_64) {
                const struct segment_command_64 *seg = (const struct segment_command_64 *)lc;
                if (strcmp(seg->segname, "__LINKEDIT") == 0) linkeditSeg = seg;
            }
            addr += lc->cmdsize;
        }
        if (!symtabCmd || !dysymtabCmd || !linkeditSeg) continue;

        // fishhook 标准公式：把文件偏移换算成运行时内存地址
        uintptr_t linkeditBase =
            (uintptr_t)slide + linkeditSeg->vmaddr - linkeditSeg->fileoff;
        const struct nlist_64 *symtab =
            (const struct nlist_64 *)(linkeditBase + symtabCmd->symoff);
        const char *strtab = (const char *)(linkeditBase + symtabCmd->stroff);
        const uint32_t *indirectSymtab =
            (const uint32_t *)(linkeditBase + dysymtabCmd->indirectsymoff);

        addr = (uintptr_t)header + sizeof(struct mach_header_64);
        for (uint32_t j = 0; j < header->ncmds; j++) {
            const struct load_command *lc = (const struct load_command *)addr;
            if (lc->cmd == LC_SEGMENT_64) {
                const struct segment_command_64 *seg = (const struct segment_command_64 *)lc;
                const struct section_64 *sects = (const struct section_64 *)(seg + 1);
                for (uint32_t k = 0; k < seg->nsects; k++) {
                    const struct section_64 *s = &sects[k];
                    uint8_t type = s->flags & SECTION_TYPE;
                    if (type == S_LAZY_SYMBOL_POINTERS ||
                        type == S_NON_LAZY_SYMBOL_POINTERS) {
                        uintptr_t *slots = (uintptr_t *)(uintptr_t)(s->addr + slide);
                        uint32_t n = (uint32_t)(s->size / sizeof(uintptr_t));
                        for (uint32_t m = 0; m < n; m++) {
                            PKCReplaceSlotIfMatch(&slots[m], symtab, strtab,
                                                  indirectSymtab, s->reserved1, m);
                        }
                    }
                }
            }
            addr += lc->cmdsize;
        }
    }
}

// 若还没授权读取专注状态，首次启动补一次授权请求（微信 Info.plist 已带
// NSFocusStatusUsageDescription）。已授权则不会弹窗。
static void PKCEnsureFocusAuthorization(void) {
    dlopen("/System/Library/Frameworks/Intents.framework/Intents", RTLD_LAZY);
    Class centerCls = NSClassFromString(@"INFocusStatusCenter");
    if (!centerCls) return;
    id center = [centerCls performSelector:@selector(defaultCenter)];
    if (!center) return;

    NSNumber *auth = [center valueForKey:@"authorizationStatus"];
    if (auth && auth.integerValue == 0) {  // INFocusStatusAuthorizationStatusNotDetermined
        SEL sel = @selector(requestAuthorizationWithCompletionHandler:);
        if ([center respondsToSelector:sel]) {
            void (*sendAuth)(id, SEL, void (^)(NSInteger)) =
                (void (*)(id, SEL, void (^)(NSInteger)))objc_msgSend;
            sendAuth(center, sel, ^(NSInteger status) {
                NSLog(@"[PKCFocusVibe] focus auth status=%ld", (long)status);
            });
        }
    }
}

__attribute__((constructor)) static void PKCTweakInit(void) {
    origPlaySound = (PKCPlaySoundFn)dlsym(RTLD_DEFAULT, "AudioServicesPlaySystemSound");
    if (!origPlaySound) {
        NSLog(@"[PKCFocusVibe] AudioServicesPlaySystemSound not found, abort");
        return;
    }
    PKCEnsureFocusAuthorization();
    PKCPatchPKC();
    NSLog(@"[PKCFocusVibe] init done, slots patched = %d", patchedSlotCount);
}
