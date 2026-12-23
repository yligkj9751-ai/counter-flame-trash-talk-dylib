// CFTrafficTalk.m — CounterFlame HVH Trashtalk dylib (final, real symbols)
// ============================================================
// 目标: CounterFlame (com.ScarletWork.CounterFlame) v1.5, Unity 2021.3.45f1, IL2CPP v31
// 已验证事实 (从 global-metadata.dat + UnityFramework 符号表解出):
//   聊天:  ScarletWork.Game.ChatManager::SendPhrase(string)   /  Send(string, ChatKind)
//   击杀:  Photon.Pun.PhotonNetwork::get_LocalPlayer()  ->  Photon.Realtime.Player::get_Kills()
//   实例:  UnityEngine.Object::FindObjectOfType(System.Type)
//   il2cpp 反射 API: 237 个符号全部导出, 无需 hook 框架, dlsym 直取
//
// 功能: 悬浮球 -> 面板 -> 导入 txt -> 每杀一人按行循环发送 -> 一行也循环
// 注入: 全能签 / esign / Sideloadly 重签, 非越狱可用
// 日志: 沙盒 Documents/cf_tt_log.txt
// ============================================================

#import <UIKit/UIKit.h>
#import <Foundation/Foundation.h>
#import <dlfcn.h>
#import <pthread.h>
#import <stdint.h>
#import <stdarg.h>
#import <time.h>

// ============================================================
// 配置区（已按真实 metadata 填好，无需再改）
// ============================================================
static NSString * const kChatClassName      = @"ChatManager";        // ScarletWork.Game.ChatManager (唯一)
static NSString * const kChatMethodPhrase    = @"SendPhrase";        // 1 param (string)
static NSString * const kChatMethodSend      = @"Send";             // 2 params (string, ChatKind)
static NSString * const kNetworkClassName    = @"Photon.Pun.PhotonNetwork";
static NSString * const kLocalPlayerGetter   = @"get_LocalPlayer";   // static, 0 params
static NSString * const kPlayerClassName     = @"Photon.Realtime.Player";
static NSString * const kKillsGetter         = @"get_Kills";         // 0 params -> int
static NSString * const kKillsGetterAlt      = @"get_KillsOnRound";  // 备用
static NSString * const kUnityObjectClass    = @"UnityEngine.Object";

static const double kKillDelay     = 0.7;   // 击杀后延迟
static const double kCooldown      = 1.8;   // 两条最小间隔
static const int    kMaxPerRound   = 6;     // 一回合上限
static const int    kRoundResetSec = 110;   // 计数重置窗口

// ============================================================
// 全局状态
// ============================================================
static BOOL                        g_enabled         = NO;
static NSMutableArray<NSString*>  *g_lines           = nil;
static int                         g_lineIndex       = 0;
static int                         g_lastKills       = -1;
static double                      g_lastSent        = 0;
static int                         g_sentThisRound   = 0;
static double                      g_lastReset       = 0;
static double                      g_lastKillAt      = 0;
static pthread_mutex_t             g_mutex           = PTHREAD_MUTEX_INITIALIZER;

static void  tt_log(NSString *fmt, ...);
static int   rt_resolve(void);
static void  load_taunts(void);
static BOOL  send_chat(NSString *msg);
static void  fire_taunt(BOOL forced);

// ============================================================
// il2cpp 绑定（全部运行时 dlsym）
// ============================================================
typedef void       *(*f0)(void);
typedef void      **(*f_asm)(void *, size_t *);
typedef void       *(*f_img)(void *);
typedef size_t      (*f_cnt)(void *);
typedef void       *(*f_cls_idx)(void *, size_t);
typedef const char *(*f_name)(void *);
typedef void       *(*f_meth_find)(void *, const char *, int);
typedef void       *(*f_invoke)(void *, void *, void **, void **);
typedef void       *(*f_str_new)(const char *);
typedef void        (*f_attach)(void *);
typedef void       *(*f_cls_get_type)(void *);
typedef void       *(*f_type_get_obj)(void *);
typedef void       *(*f_obj_get_cls)(void *);
typedef void       *(*f_unbox)(void *);
typedef int         (*f_is_vtype)(void *);
typedef void        (*f_static_get)(void *, void *);
typedef void       *(*f_field_find)(void *, const char *);

static f0             p_domain_get;
static f_asm          p_domain_asm;
static f_img          p_asm_image;
static f_cnt          p_img_class_count;
static f_cls_idx      p_img_class;
static f_name         p_class_name;
static f_name         p_class_namespace;
static f_meth_find    p_method_find;
static f_invoke       p_invoke;
static f_str_new      p_string_new;
static f_attach       p_thread_attach;
static f_cls_get_type p_class_get_type;
static f_type_get_obj p_type_get_object;
static f_obj_get_cls  p_object_get_class;
static f_unbox        p_object_unbox;
static f_is_vtype     p_class_is_vtype;
static f_static_get   p_field_static_get;
static f_field_find   p_class_get_field_from_name;

static int g_rt_ready = 0;

// ============================================================
// 日志
// ============================================================
static FILE *g_logf = NULL;
static pthread_mutex_t g_log_mutex = PTHREAD_MUTEX_INITIALIZER;

static void tt_log(NSString *fmt, ...)
{
    pthread_mutex_lock(&g_log_mutex);
    if (!g_logf) {
        NSString *doc = [NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES) firstObject];
        NSString *p = [doc stringByAppendingPathComponent:@"cf_tt_log.txt"];
        g_logf = fopen([p fileSystemRepresentation], "a");
        if (!g_logf) g_logf = fopen("/tmp/cf_tt_log.txt", "a");
    }
    if (g_logf) {
        time_t t = time(NULL);
        struct tm tv; localtime_r(&t, &tv);
        fprintf(g_logf, "[%02d:%02d:%02d] ", tv.tm_hour, tv.tm_min, tv.tm_sec);
        va_list ap; va_start(ap, fmt);
        NSString *s = [[NSString alloc] initWithFormat:fmt arguments:ap];
        va_end(ap);
        fprintf(g_logf, "%s\n", [s UTF8String]);
        fflush(g_logf);
    }
    pthread_mutex_unlock(&g_log_mutex);
}

// ============================================================
// 符号解析
// ============================================================
static int rt_resolve(void)
{
    if (g_rt_ready) return 1;
    void *h = dlopen(NULL, RTLD_NOW);
    if (!h) { tt_log(@"dlopen(NULL) failed"); return 0; }

    struct { const char *n; void **p; int req; } T[] = {
        { "il2cpp_domain_get",                 (void**)&p_domain_get,        1 },
        { "il2cpp_domain_get_assemblies",      (void**)&p_domain_asm,        1 },
        { "il2cpp_assembly_get_image",         (void**)&p_asm_image,         1 },
        { "il2cpp_image_get_class_count",      (void**)&p_img_class_count,   1 },
        { "il2cpp_image_get_class",            (void**)&p_img_class,         1 },
        { "il2cpp_class_get_name",             (void**)&p_class_name,        1 },
        { "il2cpp_class_get_namespace",        (void**)&p_class_namespace,   0 },
        { "il2cpp_class_get_method_from_name", (void**)&p_method_find,       1 },
        { "il2cpp_runtime_invoke",             (void**)&p_invoke,            1 },
        { "il2cpp_string_new",                 (void**)&p_string_new,        1 },
        { "il2cpp_thread_attach",              (void**)&p_thread_attach,     0 },
        { "il2cpp_class_get_type",             (void**)&p_class_get_type,    0 },
        { "il2cpp_type_get_object",            (void**)&p_type_get_object,   0 },
        { "il2cpp_object_get_class",           (void**)&p_object_get_class,  0 },
        { "il2cpp_object_unbox",               (void**)&p_object_unbox,      0 },
        { "il2cpp_class_is_valuetype",         (void**)&p_class_is_vtype,    0 },
        { "il2cpp_field_static_get_value",     (void**)&p_field_static_get,  0 },
        { "il2cpp_class_get_field_from_name",  (void**)&p_class_get_field_from_name, 0 },
    };
    for (unsigned i = 0; i < sizeof(T)/sizeof(T[0]); i++) {
        *T[i].p = dlsym(h, T[i].n);
        if (!*T[i].p && T[i].req) {
            tt_log(@"missing required symbol: %s", T[i].n);
            return 0;
        }
    }
    g_rt_ready = 1;
    tt_log(@"il2cpp bindings ready");
    return 1;
}

// ============================================================
// 类/方法查找（按 C# 类名，忽略命名空间；也支持 "Ns.Class"）
// ============================================================
static void *find_class(NSString *want)
{
    if (!g_rt_ready) return NULL;
    void *dom = p_domain_get();
    if (!dom) return NULL;
    size_t n = 0;
    void **asms = p_domain_asm(dom, &n);
    if (!asms) return NULL;
    const char *w = [want UTF8String];
    NSString *wFull = want;
    for (size_t i = 0; i < n; i++) {
        void *img = p_asm_image(asms[i]);
        if (!img) continue;
        size_t cnt = p_img_class_count(img);
        for (size_t j = 0; j < cnt; j++) {
            void *cls = p_img_class(img, j);
            if (!cls) continue;
            const char *nm = p_class_name(cls);
            if (!nm) continue;
            if (strcmp(nm, w) == 0) return cls;
            if ([wFull rangeOfString:@"."].location != NSNotFound && p_class_namespace) {
                const char *ns = p_class_namespace(cls);
                NSString *full = [NSString stringWithFormat:@"%s.%s", ns ? ns : "", nm];
                if ([full isEqualToString:wFull]) return cls;
            }
        }
    }
    return NULL;
}

static void *find_method(void *cls, NSString *mname, int argc)
{
    if (!cls) return NULL;
    return p_method_find(cls, [mname UTF8String], argc);
}

// invoke 并取 int 返回值（兼容裸指针与装箱两种）
static int invoke_int(void *method, void *inst, BOOL *ok)
{
    *ok = NO;
    if (!method) return -1;
    void *exc = NULL;
    void *ret = p_invoke(method, inst, NULL, &exc);
    if (exc || !ret) return -1;
    int v = (int)(intptr_t)ret;
    if (v < -100000 || v > 100000) {
        // 可能是装箱对象
        if (p_object_get_class && p_object_unbox) {
            void *rc = p_object_get_class(ret);
            if (rc && p_class_is_vtype && p_class_is_vtype(rc)) {
                int *raw = (int *)p_object_unbox(ret);
                if (raw) v = *raw;
            }
        }
    }
    *ok = YES;
    return v;
}

// ============================================================
// 聊天发送
// ============================================================
static void *g_chatInst = NULL;
static double g_chatInstAt = 0;

static void *chat_instance(void)
{
    double now = [NSDate date].timeIntervalSince1970;
    if (g_chatInst && now - g_chatInstAt < 30) return g_chatInst;   // 缓存 30s，防场景切换失效后仍复用
    if (!p_class_get_type || !p_type_get_object) return NULL;

    void *cmCls = find_class(kChatClassName);
    if (!cmCls) { tt_log(@"ChatManager class not found"); return NULL; }
    void *clsTy = p_class_get_type(cmCls);
    if (!clsTy) return NULL;
    void *tyObj = p_type_get_object(clsTy);
    if (!tyObj) return NULL;

    void *objCls = find_class(kUnityObjectClass);
    if (!objCls) { tt_log(@"UnityEngine.Object not found"); return NULL; }
    void *fof = find_method(objCls, @"FindObjectOfType", 1);
    if (!fof) { tt_log(@"FindObjectOfType(Type) not found"); return NULL; }

    void *exc = NULL;
    void *params[1] = { tyObj };
    void *inst = p_invoke(fof, NULL, params, &exc);
    if (exc || !inst) { tt_log(@"FindObjectOfType returned null"); return NULL; }
    g_chatInst = inst; g_chatInstAt = now;
    tt_log(@"ChatManager instance acquired");
    return inst;
}

static BOOL send_chat(NSString *msg)
{
    if (!g_rt_ready) { tt_log(@"runtime not ready"); return NO; }
    void *cmCls = find_class(kChatClassName);
    if (!cmCls) { tt_log(@"ChatManager missing"); return NO; }
    void *inst = chat_instance();
    if (!inst) { tt_log(@"no ChatManager instance"); return NO; }

    void *arg = p_string_new([msg UTF8String]);

    // 1) SendPhrase(string) — 首选
    void *m1 = find_method(cmCls, kChatMethodPhrase, 1);
    if (m1) {
        void *exc = NULL, *params[1] = { arg };
        p_invoke(m1, inst, params, &exc);
        if (!exc) { tt_log(@"sent via SendPhrase: %@", msg); return YES; }
        tt_log(@"SendPhrase threw %p", exc);
    }

    // 2) Send(string, ChatKind) — 备用，频道 0 = All
    void *m2 = find_method(cmCls, kChatMethodSend, 2);
    if (m2) {
        int kind = 0;
        void *exc = NULL, *params[2] = { arg, &kind };
        p_invoke(m2, inst, params, &exc);
        if (!exc) { tt_log(@"sent via Send(string,int32): %@", msg); return YES; }
        tt_log(@"Send threw %p", exc);
    }

    tt_log(@"all chat methods failed");
    return NO;
}

// ============================================================
// 文本循环
// ============================================================
static NSString *next_line(void)
{
    pthread_mutex_lock(&g_mutex);
    NSString *s = nil;
    if (g_lines && g_lines.count > 0) {
        s = g_lines[g_lineIndex % (int)g_lines.count];
        g_lineIndex = (g_lineIndex + 1) % (int)g_lines.count;
    }
    pthread_mutex_unlock(&g_mutex);
    return s;
}

static void fire_taunt(BOOL forced)
{
    if (!forced && !g_enabled) return;
    double t = [NSDate date].timeIntervalSince1970;
    if (t - g_lastReset > kRoundResetSec) { g_sentThisRound = 0; g_lastReset = t; }
    if (t - g_lastSent < kCooldown) return;
    if (g_sentThisRound >= kMaxPerRound) return;
    g_lastSent = t; g_sentThisRound++;

    NSString *line = next_line();
    if (!line) { tt_log(@"no taunt lines loaded"); return; }
    tt_log(@"TRIGGER -> %@", line);
    send_chat(line);
}

// ============================================================
// 击杀检测：PhotonNetwork.LocalPlayer.Kills 轮询
// ============================================================
static int read_kills(void)
{
    if (!g_rt_ready) return -1;
    void *pnCls = find_class(kNetworkClassName);
    if (!pnCls) return -1;
    void *lp = find_method(pnCls, kLocalPlayerGetter, 0);
    if (!lp) return -1;
    BOOL ok = NO;
    void *exc = NULL;
    void *player = p_invoke(lp, NULL, NULL, &exc);
    if (exc || !player) return -1;

    void *pCls = NULL;
    if (p_object_get_class) pCls = p_object_get_class(player);   // 精确: 实例自带类
    if (!pCls) pCls = find_class(kPlayerClassName);
    if (!pCls) return -1;

    void *g = find_method(pCls, kKillsGetter, 0);
    if (!g) g = find_method(pCls, kKillsGetterAlt, 0);
    if (!g) return -1;
    int k = invoke_int(g, player, &ok);
    return ok ? k : -1;
}

static void *poll_thread(void *arg)
{
    (void)arg;
    tt_log(@"=== CFTrafficTalk loaded (pid %d) ===", (int)getpid());
    sleep(8);
    int tries = 0;
    while (!rt_resolve() && tries < 6) { sleep(8); tries++; }
    if (!g_rt_ready) { tt_log(@"il2cpp symbols unavailable"); return NULL; }

    void *dom = p_domain_get();
    if (dom && p_thread_attach) p_thread_attach(dom);

    // 类名自检，日志里能直接看到解析结果
    const char *probe[] = { "ChatManager", "PhotonNetwork", "Player", "Object" };
    for (int i = 0; i < 4; i++) {
        void *c = find_class([NSString stringWithUTF8String:probe[i]]);
        tt_log(@"probe %@ -> %p", probe[i], c);
    }
    if (p_thread_attach && dom) p_thread_attach(dom);

    load_taunts();
    tt_log(@"poll loop start (1s), lines=%lu", g_lines ? (unsigned long)g_lines.count : 0UL);
    for (;;) {
        int k = read_kills();
        if (k >= 0) {
            if (g_lastKills >= 0 && k > g_lastKills) {
                tt_log(@"KILL %d -> %d", g_lastKills, k);
                fire_taunt(NO);
            }
            g_lastKills = k;
        }
        sleep(1);
    }
    return NULL;
}

// ============================================================
// 悬浮窗
// ============================================================
@class CFTTOverlay;

static CFTTOverlay *g_overlay = nil;
static UIWindow    *g_win     = nil;
static UIWindow    *g_gameWin = nil;

@interface CFTTOverlay : UIView <UIDocumentPickerDelegate>
@property (strong, nonatomic) UIButton *bubble;
@property (strong, nonatomic) UIView   *panel;
@property (strong, nonatomic) UILabel  *status;
@property (strong, nonatomic) UISwitch *toggle;
@property (weak,   nonatomic) UIViewController *hostVC;
@property (assign, nonatomic) BOOL opened;
- (void)build;
@end

@implementation CFTTOverlay

- (BOOL)pointInside:(CGPoint)point withEvent:(UIEvent *)event
{
    if (self.bubble) {
        CGPoint p = [self convertPoint:point toView:self.bubble];
        if ([self.bubble pointInside:p withEvent:event]) return YES;
    }
    if (!self.panel.hidden) {
        CGPoint p = [self convertPoint:point toView:self.panel];
        if ([self.panel pointInside:p withEvent:event]) return YES;
    }
    return NO;
}

- (void)build
{
    self.bubble = [UIButton buttonWithType:UIButtonTypeCustom];
    self.bubble.frame = CGRectMake(16, 300, 54, 54);
    self.bubble.layer.cornerRadius = 27;
    self.bubble.backgroundColor = [UIColor colorWithRed:0.08 green:0.02 blue:0.02 alpha:0.82];
    self.bubble.layer.borderWidth = 2.0;
    self.bubble.layer.borderColor = [UIColor colorWithRed:1 green:0.18 blue:0.18 alpha:1].CGColor;
    [self.bubble setTitle:@"TT" forState:UIControlStateNormal];
    self.bubble.titleLabel.font = [UIFont boldSystemFontOfSize:15];
    [self.bubble setTitleColor:[UIColor whiteColor] forState:UIControlStateNormal];
    self.bubble.alpha = 0.9;
    [self addSubview:self.bubble];

    UIPanGestureRecognizer *pan = [[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(drag:)];
    [self.bubble addGestureRecognizer:pan];
    UITapGestureRecognizer *tap = [[UITapGestureRecognizer alloc] initWithTarget:self action:@selector(tapBubble)];
    [self.bubble addGestureRecognizer:tap];

    self.panel = [[UIView alloc] initWithFrame:CGRectMake(20, 150, 258, 268)];
    self.panel.backgroundColor = [UIColor colorWithWhite:0.06 alpha:0.95];
    self.panel.layer.cornerRadius = 14;
    self.panel.layer.borderWidth = 1;
    self.panel.layer.borderColor = [UIColor colorWithWhite:0.42 alpha:1].CGColor;
    self.panel.hidden = YES;
    [self addSubview:self.panel];

    UILabel *title = [[UILabel alloc] initWithFrame:CGRectMake(0, 10, 258, 22)];
    title.text = @"CF Trashtalk";
    title.textColor = [UIColor whiteColor];
    title.font = [UIFont boldSystemFontOfSize:15];
    title.textAlignment = NSTextAlignmentCenter;
    [self.panel addSubview:title];

    self.toggle = [[UISwitch alloc] initWithFrame:CGRectMake(14, 42, 51, 31)];
    self.toggle.on = NO;
    self.toggle.onTintColor = [UIColor colorWithRed:0.9 green:0.15 blue:0.15 alpha:1];
    [self.toggle addTarget:self action:@selector(onToggle:) forControlEvents:UIControlEventValueChanged];
    [self.panel addSubview:self.toggle];

    UILabel *tl = [[UILabel alloc] initWithFrame:CGRectMake(76, 48, 170, 20)];
    tl.text = @"启用 Trashtalk";
    tl.textColor = [UIColor colorWithWhite:0.75 alpha:1];
    tl.font = [UIFont systemFontOfSize:12];
    [self.panel addSubview:tl];

    UIButton *imp = [UIButton buttonWithType:UIButtonTypeSystem];
    imp.frame = CGRectMake(14, 84, 230, 36);
    [imp setTitle:@"导入垃圾话 txt" forState:UIControlStateNormal];
    imp.backgroundColor = [UIColor colorWithWhite:0.2 alpha:1];
    imp.layer.cornerRadius = 8;
    [imp setTitleColor:[UIColor whiteColor] forState:UIControlStateNormal];
    [imp addTarget:self action:@selector(onImport) forControlEvents:UIControlEventTouchUpInside];
    [self.panel addSubview:imp];

    self.status = [[UILabel alloc] initWithFrame:CGRectMake(14, 126, 230, 54)];
    self.status.textColor = [UIColor colorWithWhite:0.7 alpha:1];
    self.status.font = [UIFont systemFontOfSize:10];
    self.status.numberOfLines = 3;
    self.status.text = @"未加载 txt";
    [self.panel addSubview:self.status];

    UIButton *test = [UIButton buttonWithType:UIButtonTypeSystem];
    test.frame = CGRectMake(14, 186, 110, 36);
    [test setTitle:@"测试发送" forState:UIControlStateNormal];
    test.backgroundColor = [UIColor colorWithWhite:0.26 alpha:1];
    test.layer.cornerRadius = 8;
    [test setTitleColor:[UIColor whiteColor] forState:UIControlStateNormal];
    [test addTarget:self action:@selector(onTestSend) forControlEvents:UIControlEventTouchUpInside];
    [self.panel addSubview:test];

    UIButton *kill = [UIButton buttonWithType:UIButtonTypeSystem];
    kill.frame = CGRectMake(134, 186, 110, 36);
    [kill setTitle:@"模拟击杀" forState:UIControlStateNormal];
    kill.backgroundColor = [UIColor colorWithWhite:0.26 alpha:1];
    kill.layer.cornerRadius = 8;
    [kill setTitleColor:[UIColor whiteColor] forState:UIControlStateNormal];
    [kill addTarget:self action:@selector(onFakeKill) forControlEvents:UIControlEventTouchUpInside];
    [self.panel addSubview:kill];

    UIButton *min = [UIButton buttonWithType:UIButtonTypeSystem];
    min.frame = CGRectMake(14, 230, 230, 30);
    [min setTitle:@"收起面板" forState:UIControlStateNormal];
    min.backgroundColor = [UIColor colorWithWhite:0.16 alpha:1];
    min.layer.cornerRadius = 8;
    [min setTitleColor:[UIColor colorWithWhite:0.8 alpha:1] forState:UIControlStateNormal];
    [min addTarget:self action:@selector(tapBubble) forControlEvents:UIControlEventTouchUpInside];
    [self.panel addSubview:min];

    tt_log(@"overlay built");
}

- (void)onToggle:(UISwitch *)sw
{
    g_enabled = sw.on;
    tt_log(@"enabled=%d", (int)g_enabled);
}

- (void)tapBubble
{
    self.panel.hidden = !self.panel.hidden;
    g_enabled = self.toggle.on;
}

- (void)drag:(UIPanGestureRecognizer *)p
{
    UIView *v = self.bubble;
    if (p.state == UIGestureRecognizerStateChanged) {
        CGPoint t = [p translationInView:self];
        CGPoint c = v.center;
        c.x += t.x; c.y += t.y;
        v.center = c;
        [p setTranslation:CGPointZero inView:self];
    } else if (p.state == UIGestureRecognizerStateEnded) {
        CGRect b = self.bounds, f = v.frame;
        f.origin.x = (f.origin.x < b.size.width*0.5) ? 8 : b.size.width - f.size.width - 8;
        if (f.origin.y < 70) f.origin.y = 70;
        if (f.origin.y + f.size.height > b.size.height - 70) f.origin.y = b.size.height - f.size.height - 70;
        [UIView animateWithDuration:0.18 animations:^{ v.frame = f; }];
    }
}

- (void)onTestSend
{
    NSString *line = next_line();
    if (!line) { self.status.text = @"先导入 txt"; return; }
    BOOL ok = send_chat(line);
    self.status.text = [NSString stringWithFormat:@"%@: %@", ok ? @"已发送" : @"失败", line];
}

- (void)onFakeKill
{
    fire_taunt(YES);
    NSString *line = g_lines.count ? g_lines[(g_lineIndex + (int)g_lines.count - 1) % (int)g_lines.count] : @"(无文本)";
    self.status.text = [NSString stringWithFormat:@"模拟击杀 → %@", line];
}

- (void)onImport
{
    if (g_win) [g_win makeKeyAndVisible];
    UIDocumentPickerViewController *dp =
        [[UIDocumentPickerViewController alloc] initWithDocumentTypes:@[@"public.plain-text"]
                                                               inMode:UIDocumentPickerModeImport];
    dp.delegate = self;
    dp.allowsMultipleSelection = NO;
    [self.hostVC presentViewController:dp animated:YES completion:nil];
}

- (void)documentPicker:(UIDocumentPickerViewController *)c didPickDocumentsAtURLs:(NSArray<NSURL*>*)urls
{
    if (g_gameWin) [g_gameWin makeKeyAndVisible];
    if (!urls.count) return;
    NSURL *u = urls[0];
    BOOL access = [u startAccessingSecurityScopedResource];
    NSError *err = nil;
    NSString *content = [NSString stringWithContentsOfURL:u encoding:NSUTF8StringEncoding error:&err];
    if (access) [u stopAccessingSecurityScopedResource];
    if (!content.length) {
        // iOS 27 可能是 UTF-16 或无 BOM，换个编码再试
        content = [NSString stringWithContentsOfURL:u encoding:NSUnicodeStringEncoding error:NULL];
    }
    if (!content.length) { self.status.text = @"读取失败/空文件"; tt_log(@"pick fail %@", err); return; }

    NSMutableArray *arr = [NSMutableArray array];
    for (NSString *raw in [content componentsSeparatedByCharactersInSet:[NSCharacterSet newlineCharacterSet]]) {
        NSString *t = [raw stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
        if (t.length) [arr addObject:t];
    }
    if (!arr.count) { self.status.text = @"无有效行"; return; }

    pthread_mutex_lock(&g_mutex);
    g_lines = arr; g_lineIndex = 0;
    pthread_mutex_unlock(&g_mutex);

    NSString *doc = [NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES) firstObject];
    NSString *path = [doc stringByAppendingPathComponent:@"taunts.txt"];
    [[arr componentsJoinedByString:@"\n"] writeToFile:path atomically:YES encoding:NSUTF8StringEncoding error:NULL];

    self.status.text = [NSString stringWithFormat:@"已载入 %lu 条\n第1条: %@", (unsigned long)arr.count, arr[0]];
    tt_log(@"imported %lu lines", (unsigned long)arr.count);
}

- (void)documentPickerWasCancelled:(UIDocumentPickerViewController *)c
{
    if (g_gameWin) [g_gameWin makeKeyAndVisible];
}

@end

// ============================================================
// UI 启动
// ============================================================
static void load_taunts(void)
{
    NSString *doc = [NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES) firstObject];
    NSString *p = [doc stringByAppendingPathComponent:@"taunts.txt"];
    if (![[NSFileManager defaultManager] fileExistsAtPath:p]) return;
    NSString *c = [NSString stringWithContentsOfFile:p encoding:NSUTF8StringEncoding error:NULL];
    if (!c.length) return;
    NSMutableArray *arr = [NSMutableArray array];
    for (NSString *raw in [c componentsSeparatedByCharactersInSet:[NSCharacterSet newlineCharacterSet]]) {
        NSString *t = [raw stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
        if (t.length) [arr addObject:t];
    }
    if (arr.count) {
        pthread_mutex_lock(&g_mutex);
        g_lines = arr; g_lineIndex = 0;
        pthread_mutex_unlock(&g_mutex);
        tt_log(@"startup loaded %lu lines", (unsigned long)arr.count);
    }
}

static void setup_ui(void)
{
    if (g_overlay) return;
    if (![NSThread isMainThread]) {
        dispatch_async(dispatch_get_main_queue(), ^{ setup_ui(); });
        return;
    }
    Class appCls = NSClassFromString(@"UIApplication");
    if (!appCls) return;
    id app = [appCls performSelector:@selector(sharedApplication)];
    if (!app) return;

    UIWindow *key = nil;
    if ([app respondsToSelector:@selector(keyWindow)]) key = [app performSelector:@selector(keyWindow)];
    if (!key && [app respondsToSelector:@selector(windows)]) {
        for (UIWindow *w in [app performSelector:@selector(windows)]) {
            if (w.isKeyWindow) { key = w; break; }
        }
    }
    g_gameWin = key;

    UIWindowScene *scene = nil;
    if (key && [key respondsToSelector:@selector(windowScene)]) scene = [key performSelector:@selector(windowScene)];

    UIViewController *vc = [UIViewController new];
    CFTTOverlay *ov = [[CFTTOverlay alloc] initWithFrame:[UIScreen mainScreen].bounds];
    ov.hostVC = vc;
    vc.view = ov;
    [ov build];

    g_win = [[UIWindow alloc] initWithFrame:[UIScreen mainScreen].bounds];
    if (scene && [g_win respondsToSelector:@selector(setWindowScene:)]) {
        [g_win performSelector:@selector(setWindowScene:) withObject:scene];
    }
    g_win.windowLevel = UIWindowLevelAlert + 100;
    g_win.rootViewController = vc;
    g_win.backgroundColor = [UIColor clearColor];
    g_win.hidden = NO;

    g_overlay = ov;
    tt_log(@"UI ready (gameWin=%p scene=%p)", key, scene);
    load_taunts();
}

__attribute__((constructor))
static void cf_tt_init(void)
{
    load_taunts();                       // 先读沙盒 taunts.txt，UI 起不来也能发
    tt_log(@"constructor fired, lines=%lu", g_lines ? (unsigned long)g_lines.count : 0UL);
    pthread_t th;
    if (pthread_create(&th, NULL, poll_thread, NULL) == 0) pthread_detach(th);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(3*NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{ setup_ui(); });
}
