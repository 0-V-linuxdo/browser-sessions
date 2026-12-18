# arc2zen-cookies — Arc → Zen 浏览器 Cookie 无缝可视化导入工具

对照 **[Ardia Browser (`ardia-browser/ardia`)](https://github.com/ardia-browser/ardia)** 的开源 Rust 导入子系统实现，专为解决 **Zen Browser 1.24b+ 原生 Arc 导入器不迁移站点 Cookie**（上游 Firefox `ChromeProfileMigrator` 已于 Firefox 112 移除外部浏览器 Cookie 迁移，导致迁移后所有站点登录态丢失）而编写的零依赖辅助工具。

无需 `pip` 安装任何第三方依赖，直接使用 macOS 自带 `/usr/bin/python3`（或双击目录内的 `启动可视化站点迁移面板.command`）即可运行。

## 核心特性

1. **可视化站点筛选器（`--gui` 与 `sites` 子命令，免钥匙串秒扫）**
   - **免弹窗即时预览**：直接从只读 SQLite 快照解析未加密的站点主域名（`baseDomain`）、子域名、Cookie 名称与最近活跃时间，打开面板时不触发 macOS 钥匙串弹窗。
   - **登录态信号识别与追踪器过滤**：自动标记含有 `user_session`、`SID` / `__Secure-1PSID`、`auth_token`、`SESSDATA`、`_t` 等登录凭证特征的站点，支持自动过滤纯第三方广告/统计追踪域名，提供 **`⚡ 一键仅选疑似登录态站点`** 与 **`🆕 仅选 Zen 缺失站点`**。
   - **与 Zen 实时对比 & `Shift + 点击` 批量连选**：自动对比目标 Zen `cookies.sqlite` 已有站点与时间戳新旧，支持按域名 / 子域名 / Cookie 名实时搜索、4 种排序、展开查看子域与 Cookie 名，以及 `Shift + 点击` 区间连选。
2. **隔离只读数据库快照（对齐 Ardia `sqlite.rs` `Snapshot::copying`）**
   将 Arc 各 Profile 下的 `Network/Cookies`（或 `Cookies`）连同 `-wal`、`-journal`（排除实时共享内存 `-shm`）复制到 `0700` 临时目录并以 `file:...?mode=ro` 打开，全程零写入、零锁冲突，不触碰 Arc 原始文件。
3. **按需内存解锁钥匙串 + macOS 原生 `CommonCrypto` 解密 + Chromium v24 域名绑定校验（对齐 `chromium_secrets.rs`）**
   仅在实际预演或导入所选站点时读取 macOS 钥匙串 `("Arc Safe Storage", "Arc")`，通过 `ctypes` 直接调用 macOS `libSystem.B.dylib` 的 `CCCrypt` 解密 `v10` AES-128-CBC（零命令行参数密钥泄露），严格使用 `hmac.compare_digest` 校验并剥离 Chromium `meta.version >= 24` 前置的 32 字节 `SHA-256(host_key)` 域名哈希，退出时立即清零内存密钥。
4. **Arc 多 Profile / Space ↔ Zen 容器（`userContextId`）自动对齐**
   解析 Arc `Local State` 与 `StorableSidebar.json`（自动忽略 `littleBrowser`），并内置纯 Python `mozLz4` 解码器读取 Zen `zen-sessions.jsonlz4`、`installs.ini` / `profiles.ini` 与 `containers.json`，自动将 `Default` 与多 Profile 对齐到对应的 Zen 容器身份。
5. **Gecko Schema 16/17 原生兼容、CHIPS 分区无损转换与一键回滚**
   自动检测 Zen `PRAGMA user_version`（适配 Schema 16/17 的 13 位毫秒级 `expiry`、16 位微秒级 `creationTime` / `lastAccessed` / `updateTime`、`SAMESITE_UNSET = 256` 及 `^partitionKey=%28https%2C<baseDomain>%29` 分区属性），写入前自动生成含 SHA-256 清单的完整备份并执行 `PRAGMA quick_check` 校验，支持一键 `rollback`。

## 快速开始

```bash
git clone https://github.com/0-V-linuxdo/arc2zen-cookies.git
cd arc2zen-cookies

# 方式 A（推荐）：启动本地可视化站点筛选与迁移面板 (127.0.0.1)
# 也可在 Finder 中直接双击 `启动可视化站点迁移面板.command`
/usr/bin/python3 arc2zen_cookies.py --gui

# 方式 B：终端免钥匙串查看站点列表（可加 --only-auth 或 --missing-in-zen 或 --search <关键词>）
/usr/bin/python3 arc2zen_cookies.py sites --hide-trackers

# 方式 C：命令行仅导入疑似含登录态的站点（先 --dry-run 预演，再正式写入）
/usr/bin/python3 arc2zen_cookies.py import --only-auth-sites --skip-trackers --include-session --dry-run
/usr/bin/python3 arc2zen_cookies.py import --only-auth-sites --skip-trackers --include-session --quit-zen -y

# 一键回滚到最近一次导入前备份
/usr/bin/python3 arc2zen_cookies.py rollback --quit-zen
```

## 运行测试

```bash
/usr/bin/python3 test_arc2zen_cookies.py
```

## 安全与隐私说明

- 本地可视化面板仅绑定回环地址 `127.0.0.1` 随机空闲端口，且所有状态与写入接口均强制校验一次性随机 `X-Arc2Zen-Token` CSRF 令牌，防止跨站网页探测或调用。
- 所有的钥匙串派生密钥仅驻留进程内存并在退出时清零，不会写入任何日志、临时文件或备份清单。

## 开源协议

本项目基于 [GNU General Public License v3.0 (GPL-3.0)](./LICENSE) 协议开源。
