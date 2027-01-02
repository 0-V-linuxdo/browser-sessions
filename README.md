# browser-sessions — 跨浏览器全向登录会话 · 拓展与配置 · 打开标签页一键互导工作台 (v0.2.21)

> 原 `arc2zen-cookies` / `chromium2firefox-sessions` 统一升级为 **`browser-sessions`**（采用 `0.x.x` 版本规范，保留 `chromium2firefox_sessions.py` 与 `arc2zen_cookies.py` 兼容入口）。

无需 `pip` 安装任何第三方依赖，直接使用系统自带 Python 3（macOS `/usr/bin/python3`，或在 Finder 中双击 `启动可视化站点迁移面板.command`）即可完成 **Chromium 内核 ↔ Chromium 内核**、**Gecko 内核 ↔ Gecko 内核**、**Chromium 内核 ↔ Gecko 内核** 全向**站点登录会话**、**浏览器拓展 + 本地配置**与**当前打开标签页（固定 + 普通标签页）**一键互导，以及便携包（`.json` / 口令保护 `.psb`）导入与导出。

## 支持的四向互导与浏览器矩阵

支持任意两款受支持浏览器之间的双向登录态迁移（例如 **`Helium → ego lite`**、**`Arc → Zen Browser`**、**`Firefox → Zen Browser`**、**`Zen Browser → Google Chrome`**）：

- **Chromium 内核（Blink / V8，既可作来源，也可作目标）**：
  **Helium**（原生适配 `Helium Storage Key`）、**ego lite / ego**（原生适配 `ego safe storage` 与 `Default/Cookies` 直挂布局）、**Arc**（含 `StorableSidebar.json` Spaces 提取）、**Google Chrome**（Stable / Beta / Dev / Canary）、**Dia**、**Comet**、**Tabbit**、**Brave**（Stable / Beta / Nightly）、**Microsoft Edge**（Stable / Beta / Dev / Canary）、**Vivaldi**（Stable / Snapshot）、**Opera**（Stable / GX / Beta / Developer）、**Thorium**、**Chromium**（以及任意自定义 `User Data` 目录）。
- **Gecko 内核（SpiderMonkey，既可作来源，也可作目标）**：
  **Zen Browser**（Stable / **Zen Twilight**，含 `zen-sessions.jsonlz4` Workspaces 容器对齐）、**Mozilla Firefox**（Stable / **Firefox Beta** / **Firefox Developer Edition** / **Firefox Nightly** / **Firefox ESR**，按 `compatibility.ini` 与渠道配置自动匹配各版本独立默认 Profile）、**Floorp**、**LibreWolf**、**Waterfox**、**Mullvad Browser**（以及任意自定义 Gecko Profile 目录）。
- **便携会话包（Portable Session Bundle）**：
  支持将勾选站点的三层会话导出为无损代理安全 `.json` 或 `PBKDF2-HMAC-SHA256`（210,000 轮 Encrypt-then-MAC）加密 `.psb` 会话文件，并随时导回任意 Chromium 或 Firefox 浏览器。

## 核心能力 (v0.2.21)

1. **拓展 + 对应配置 + 详情页开关/快捷键/单身份隔离四向无损互导（`storage.local` + `storage.sync` + `IndexedDB` + `Allow User Scripts`/文件网址/按需点击/快捷键/启停/隐私窗口/工具栏固定）**
   - **跨内核智能匹配、通用词防撞库、官方 `browser-mappings` 与 MV3 安全转码直装**：内置 70+ 款主流拓展跨平台 ID 注册表（Violentmonkey、Tampermonkey、Stylus、uBlock Origin、Dark Reader、Bitwarden、1Password、小电视空降助手、Voyager、pakku、Read Frog、Immersive Translate、Vimium、Saladict、ZeroOmega、React/Vue DevTools 等）与 Mozilla AMO REST API v5（含 `browser-mappings/?browser=chrome` 映射表、精确全名优先双阶段校验与通用短词防误匹配保护）；目标为 Firefox / Zen Browser 时优先复用本机签名 `.xpi` 或下载校验 AMO `SHA-256` 签名包，对本地未打包 MV3 开发拓展及目标已开启 `xpinstall.signatures.required=false` 时的兼容 Chrome WebExtension 自动执行 Chromium MV3 → Gecko MV3 清单转码（`background.service_worker` → `background.scripts`、`userScripts` 移入 `optional_permissions`、规范化 `declarative_net_request` 与根路径 `/` 资源引用、校验 `_locales` 与 `default_locale` 一致性，自动拦截 `oauth2`/`offscreen`/`debugger` 等 Chrome 专有二进制/运行时拓展）并预分配 `extensions.webextensions.uuids` 实现零点击激活。
   - **详情页配置全量重签、单身份直装、跨分身 `location=1` 原生晋升与消除第三方角标/弹窗**：内置 Chromium `PrefHashCalculator`（`HMAC-SHA256`）与 M146+ `EncryptedHashStore`（OSCrypt `v10`/`v11` `settings_encrypted_hash` + `super_encrypted_hash`）双向自检重签器，全向同步 `Allow User Scripts`（`user_scripts_enabled` + `user_scripts_worlds` ↔ Gecko `userScripts` 可选权限）、允许访问文件网址（`newAllowFileAccess`）、网站访问按需点击（`withholding_permissions` + `runtime_granted_permissions`）、拓展快捷键（`extensions.commands`）、无痕/隐私窗口权限（`incognito` ↔ `internal:privateBrowsingAllowed`）、启停状态（`state` / `disable_reasons` ↔ `userDisabled`）、侧载 MV3 站点匹配授权及工具栏固定顺序（`pinned_extensions` ↔ `nav-bar`）；同内核迁移优先按单目标身份直装 `location=1`（含 `_metadata/verified_contents.json`）或 `location=4` 未打包模式，不写全局 `External Extensions`，并对历史跨内核迁移留下的 `External Extensions/*.json` 在全分身均已下载落盘后自动跨所有分身联动重签晋升为原生商店态 `location=1`、清理遗留 `.json`（彻底消除 `Added by a third-party` 橙色角标回弹，同时清理未确认 `[8192]` 弹窗残留并支持字节级回滚）。
   - **配置全分层无损转码、跨内核运行时标志净化与数据库自愈**：支持 Chromium LevelDB（`Local Extension Settings` / `Sync Extension Settings` / Blink `IndexedDB` 含 `>64 KiB` 外置 `.indexeddb.blob` Snappy 解包）与 Gecko WebExtensions（`3647222921wleabcEoxlt-eengsairo.sqlite` Schema v27 `is_auto_locale` + 局部区域索引 + 引用计数触发器 + `.files/` Snappy Framed 大文件 + `storage-sync-v2.sqlite` `user_version = 2`，自动无损自愈旧版 `auto_locale` 拓展库）双向直写、空字典 `{}` 覆盖清理、自动剥离/修正跨内核缓存字段（如 Arc `chromiumVariant`、`sidePaneltabId`、`isFirefox`）、Stylus `stylish` IndexedDB ↔ `dbInChromeStorage` 跨内核样式桥接以及 `chrome-extension://` ↔ `moz-extension://` 源前缀自动重写。
2. **三层登录态全向无损转换：HTTP Cookies + DOM `Local Storage` + Firebase `IndexedDB`**
   - **HTTP Cookies（惰性按需多钥匙串自校准回退 + 已卸载浏览器零弹窗过滤 + Schema 24 `has_cross_site_ancestor=1` / Gecko Schema 16 双向对齐）**：在 `Tabbit → ego lite`、`Helium → ego lite` 等同内核不同浏览器互导时，采用惰性按需候选钥匙串步进与已安装 `.app` 存在性门禁（彻底根治已卸载浏览器遗留目录触发孤儿钥匙串授权弹窗），按 AES-128-CBC PKCS#7 + Chromium `meta.version >= 24` 的 32 字节 `SHA-256(host_key)` 域绑定前缀逐个自检回退与目标端跨兄弟分身（`Cookies` / `Login Data` / `Web Data`）现役密钥校准，杜绝本机遗留旧版同名钥匙串导致静默解密失败，对非分区 Cookie 严格对齐原生 `has_cross_site_ancestor = 1` 唯一索引防重复冲突行，并完整覆盖氚云（`h3_token` / `h3_EngineCode` / `ASP.NET_SessionId` / `h3_loginInfo`）、钉钉文档等企业 SaaS 登录凭证；跨内核互导自动往返转换 CHIPS 分区（`top_frame_site_key` ↔ `^partitionKey`）与毫秒级过期时间。
   - **DOM `Local Storage`（LevelDB Castagnoli `CRC32C` ↔ Gecko LSNG + QuotaManager 零阻塞原位同步）**：内置完整 C++ LevelDB 32KB `CRC32C` 块读写器与 Gecko LSNG（Snappy + UTF-16LE/UTF-8 + `ls/usage` 一致性清理）双向引擎，无损保留非配对 UTF-16 代理项（Lone Surrogates），对已存在站点原位同步 `storage.sqlite` `origin.client_usages` 而保持 `cache.valid = 1`（彻底消除 500+ 站点与上千标签页配置下的 `QuotaManager` 30 秒冷启动锁库），自动恢复 Discord 网页版因活跃标签页 `hideToken()` 从磁盘暂删至内存的 LevelDB 预墓碑 `token`/`tokens`，内置双向新旧令牌签发时间戳与心跳新鲜度防反向覆盖保护（即使在默认覆盖模式下，源端尚未走完 `4004` 清理的旧失效令牌也绝不会反向覆盖目标端已重新登录的新有效会话），跨内核互导自动剥离 `dbind` 设备绑定 Cookie、`installation_id_v3`、`deviceProperties`、`gateway_encoding_override`、`ApexExperimentStore` 脏缓存并清理陈旧 `CacheStorage` 与 `cache2` HTTP 磁盘缓存，同时自动为 Gecko / Zen 写入 `browser.tabs.unloadOnLowMemory = false` 与 `permissions.sqlite` 持久化存储授权（防止后台低内存卸载标签页丢失内存 `token`），并支持 Telegram Web `/k/` 与 `/a/` 双端密钥自动互补。
   - **Firebase Auth (`firebaseLocalStorageDb`) 双向合成**：支持 Blink v21 / V8 `ValueSerializer`（`idb_cmp1` + `ExistsEntryKey` 版本索引）与 Gecko IndexedDB（Schema v432 + Snappy SpiderMonkey `JSStructuredClone v9`）双向无损读写。
3. **打开标签页（固定 + 普通标签页）四向无损迁移与 `Lumno` 插件零冲突联动**
   - **Chromium `SNSS` v1/v3 ↔ Firefox `sessionstore.jsonlz4` / Zen `zen-sessions.jsonlz4` ↔ 便携包全向互导**：完整解析并合成 Chromium `Sessions/Session_*` 二进制 `SNSS` 命令流（含 Arc `StorableSidebar.json` 回退、多窗口分组、活跃标签、固定状态、标签组名称/颜色与 `session.restore_on_startup = 1` 自动开启，同步清理陈旧 `Sessions_Encrypted/`）与 Firefox / Zen Browser 会话存储（含 `zen-sessions-backup/clean.jsonlz4`、`recovery.jsonlz4`、工作区 `zenWorkspace` / 容器 `userContextId` 对齐与 `browser.sessionstore.resume_session_once = true`），跨内核自动双向改写 `chrome-extension:// ↔ moz-extension://` 与 `chrome://extensions/ ↔ about:addons` 并过滤空白新标签页，全程纳入 `SHA-256` 预写快照支持一键回滚。
   - **`Lumno` 插件固定标签恢复零冲突对齐**：迁移标签页时（含 `--only-tabs`）自动将目标浏览器 `Lumno`（`storage.local._x_extension_pinned_tab_snapshot_2026_unique_`）同步为合并去重后的最终 HTTP(S) 固定标签快照（自动识别 `/login?redirectUrl=...` 与 `rednote.com ↔ xiaohongshu.com` 等重定向同源双生固定标签），避免启动时 `Lumno` 重复派生固定标签；仅迁移拓展而未勾选标签页时，自动将目标端 `Lumno` 快照对齐至目标浏览器自身原有固定标签，杜绝源端固定标签意外串入。
4. **零误伤瞬态 WAF 指纹八维正交剥离对齐 + `cache2` / `SessionStore` 固定标签全备份净化 + macOS 系统代理 SOCKS5h/连接池调优 + 20 组一级 SSO 联动**
   - 默认跨全量 `originAttributes`（含 CHIPS `^partitionKey` 分区与多容器，兼容 `--no-cookies` 模式）剥离 `cf_clearance`、`__cf_bm`、`_cfuvid`、`_abck`、`acw_sc__v2` 等绑定旧浏览器指纹的瞬态反爬记录，目录扫描与工作台筛选采用 `{WAF/非WAF} × {分区/非分区} × {持久/会话}` 八维正交分桶（导入后刷新零纯 WAF 幽灵「未收录」残留，也不会在多 Cookie 站点重复扣减），定向清理目标系统 `cache2` 旧 HTML/字节码缓存、Discord `CacheStorage`（`libdiscore-wasm-fetch`）与 `zen-sessions.jsonlz4` / `zen-sessions-backup/*.jsonlz4` / `recovery*.jsonlz4` 中对应站点的旧 `sessionStorage` / `cacheKey` / `csp` 状态（100% 保留 Zen 工作区、固定状态与 `zenSyncId`），并自动将 Gecko 本地代理连接池上限调优至 `256`、关闭代理下的 `network.http.http2.websockets` 多路复用死锁且强制 macOS 系统代理 SOCKS 走 SOCKS5 远程域名解析（`default_pac_script_socks_version = 5`、`socks5_remote_dns = true`、`socks_remote_dns = true`，防止 Fake-IP / IPv6 与多标签请求导致 Discord WebSocket 网关卡死在 `"Did you know"`）；内置 `discord.com ↔ discordapp.com ↔ discord.gg`、`chatgpt.com ↔ openai.com`、`google.com ↔ youtube.com`、`claude.ai ↔ claude.com`、`x.com ↔ twitter.com` 等 20 组 SSO 主域自动联动。
5. **双模式全视口自适应可视化面板（默认小白友好的「向导版」四步分步引导 + 一键切换「极客版 (Geek)」高密度全量工作台）、官方浏览器 App 图标引擎、中/英自适应双语切换、全链路异步更新态反馈与双向 SHA-256 快照回滚**
   - **「向导版」按需惰性读取四步引导 + 「极客版」实时无损切换**：默认打开零技术术语的四步引导流程（① 轻量毫秒级扫描选择搬出与搬入浏览器及多账号分身，全程零控件锁定、支持连续点击即时抢占与多分身 `全选 · 反选 · 清空` → ② 进入后按需并行读取目录，支持网站域名/插件名称 `A → Z` / `Z → A` 双向同步排序与持久化、`全选当前 · 反选 · 清空` 动态状态联动、`Shift + 点击` 区间连选及网站总开关自定义子集无损暂存恢复 → ③ 确认冲突策略、自动重启配合或直接导出普通 `.json` / 密码加密 `.psb` 备份包 → ④ 克制中性表面展示完成验收卡片、待装插件一键引导页与「撤销本次搬家」后悔药）；顶栏提供 `向导版` / `极客版` 切换开关并自动持久化至 `localStorage`，两种模式共享同一底层状态机与 `loadedCatalogKey` 目录缓存。
   - **官方浏览器 App 图标引擎、规范化内核标识与中/英自适应语言选择器**：内置 `/api/browser_icon/<browser_id>` 图标服务（支持 `ETag` / `304` 协商缓存与强制刷新同步），在 macOS 上通过 AppKit `NSRunningApplication.icon` 与 `NSWorkspace.sharedWorkspace.iconForFile:`（`IconServices`）直接提取本机实际显示的真实图标（完整覆盖 `Assets.car` 现代编译图标如 Zen Browser / Dia 自选图标、Finder 自定义粘贴图标 `Icon\r`、运行态 Dock 图标及 `.icns` 回退），并为未安装浏览器内置 22 款零渐变官方品牌矢量 SVG 兜底，统一覆盖向导卡片、路线确认横幅、完成验收面板与极客版路由栏；引擎分类统一规范为 `Chromium 内核`（`Chromium`）与 `Gecko 内核`（`Gecko`）；界面语言按访问浏览器系统语言自适应（中文环境默认简体中文，非中文环境自动切换为英文，支持 `?lang=zh|en` 参数覆盖），并在顶栏提供对标成熟国际化项目的当前语言下拉菜单（英文界面显示 `English ▾`，中文界面显示 `简体中文 ▾`，下拉展开原生自称语言列表并持久化至 `localStorage`，切换过程零刷新、零状态丢失）。
   - **单屏桌面全高布局与全链路防竞态保护**：左上角整合来源/互换/目标/配置/运行状态路由栏，首次打开页面通过本地回环连接进程归属自动将**当前访问浏览器设为默认目标浏览器**并标注 `(当前浏览器)`、按真实登录态丰富度自动选取另一款活跃主力浏览器作为默认来源，并通过当前浏览器独立的 `localStorage` 自动记忆上次使用的**来源 + 目标浏览器**、目标配置文件、来源配置勾选状态、策略开关、界面模式与当前视图，刷新页面即刻无闪烁恢复；列表区自适应撑满视口无底部留白与无横向溢出，支持 Shift 区间连选与按住 Shift 点击导出按钮设口令导出加密 `.psb` 会话包，守护进程热更新后支持同源 CSRF 令牌无感续期，零 Emoji、零渐变），内置单调纪元（`catalogOpSeq`）防竞态全链路异步加载反馈（切换来源/目标浏览器、一键互换、切换目标配置、勾选来源配置、右上角强制刷新清缓存、加载/解密 `.psb` 会话包、导出、回滚及启动目标浏览器时，均同步联动顶部状态徽章旋转指示、列表区进度条与旧数据半透明防误触锁定、底部摘要进度提示与按钮独立加载动画，切换失败时自动清空旧浏览器残留行），支持直接加载明文 `.json` 与口令保护 `.psb` 会话包；当目标浏览器处于运行状态（包括默认向当前浏览器自身导入或回滚）时，确认后均在完成源端解密后自动优雅关闭目标浏览器、清理残留死锁与崩溃恢复弹窗标记，并在写入完成后自动重启恢复结果报告页（CLI 可加 `--no-relaunch` 保持关闭，或加 `--open-target` / 点击面板「启动目标浏览器」一键拉起原本未运行的浏览器）。

## 快速开始

```bash
git clone https://github.com/0-V-linuxdo/browser-sessions.git
cd browser-sessions

# 1. 启动本地可视化工作台 (127.0.0.1)，或在 Finder 中直接双击 `启动可视化站点迁移面板.command`
/usr/bin/python3 browser_sessions.py --gui

# 2. Chromium -> Chromium 示例：从 Helium 迁移指定站点到 ego lite
/usr/bin/python3 browser_sessions.py --source helium --target "ego(lite)" sites --only-auth
/usr/bin/python3 browser_sessions.py --source helium --target ego-lite import --domain github.com,chatgpt.com,google.com --include-session --dry-run
/usr/bin/python3 browser_sessions.py --source helium --target ego-lite import --domain github.com,chatgpt.com,google.com --include-session --quit-target -y

# 3. Firefox -> Firefox 示例：从 Firefox 迁移到 Zen Browser
/usr/bin/python3 browser_sessions.py --source firefox --target zen import --only-auth-sites --include-session --quit-target -y

# 4. 查看或一键迁移拓展 + 配置、当前打开标签页（自动对齐 Lumno 快照防冲突）
/usr/bin/python3 browser_sessions.py --source arc --target zen extensions
/usr/bin/python3 browser_sessions.py --source tabbit tabs
/usr/bin/python3 browser_sessions.py --source tabbit --target ego-lite --target-profile "Profile 2" import --only-tabs --quit-target -y
/usr/bin/python3 browser_sessions.py --source arc --target zen import --only-extensions --include-tabs --quit-target -y
/usr/bin/python3 browser_sessions.py --source zen --target helium import --include-extensions --extension violentmonkey,stylus --quit-target -y

# 5. 导出与导入便携包（同时打包登录会话 + 拓展与配置，支持可选口令加密 .psb）
/usr/bin/python3 browser_sessions.py --source helium export -o my-sessions.psb --only-auth-sites --include-extensions --bundle-passphrase "your-passphrase"
/usr/bin/python3 browser_sessions.py --from-bundle my-sessions.psb --bundle-passphrase "your-passphrase" --target zen import --include-session --include-extensions --quit-target -y

# 6. 一键原子回滚任意目标浏览器（Cookie / LS / IDB / 已装拓展与配置一并无损恢复）
/usr/bin/python3 browser_sessions.py --target ego-lite rollback --quit-target
```

## 运行测试

```bash
/usr/bin/python3 -B test_browser_sessions.py
```

## 开源协议

本项目基于 [GNU General Public License v3.0 (GPL-3.0)](./LICENSE) 协议开源。
