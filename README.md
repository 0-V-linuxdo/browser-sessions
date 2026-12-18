# arc2zen-cookies — Arc → Zen 浏览器 Cookie & Local Storage 跨内核迁移工具 (v1.3.0)

对照 **[Ardia Browser (`ardia-browser/ardia`)](https://github.com/ardia-browser/ardia)** 的开源 Rust 导入子系统实现，专为解决 **Zen Browser 1.24b+ 原生 Arc 导入器不迁移站点登录态**而编写的零依赖跨内核存储迁移工具。

无需 `pip` 安装任何第三方包，直接使用 macOS 自带 `/usr/bin/python3`（或双击目录内的 `启动可视化站点迁移面板.command`）即可运行。

## 核心能力 (v1.3.0)

1. **双引擎跨内核迁移：HTTP Cookies + DOM `Local Storage`（LevelDB → Gecko LSNG）**
   - **解决 Telegram Web / Discord / 现代 SPA 登录态丢失**：内置零依赖纯 Python **Chromium LevelDB 解析器**（支持 `MANIFEST` 活跃表追踪、32 KiB 块日志解析、SSTable 索引区间剪枝与 C 切片级 Snappy 解压），将 Arc 的 `Local Storage/leveldb` 无损转换为 Zen（Firefox 内核）的 **LSNG** 存储结构（`storage/default/<origin>/ls/data.sqlite` Schema v80 + `.metadata-v2` + `storage.sqlite` 配额缓存刷新，兼容未配对 UTF-16 代理项回退），无需解锁钥匙串即可直接恢复 Telegram Web (`user_auth` / `dc*_auth_key` / `account1`)、Discord (`token` / `MultiAccountStore`) 及各类 JWT 前端应用会话。
2. **整站原子覆盖（Site-Cohort Atomic Replace）— 根治 Google / Gemini 等多凭证站点“新旧撕裂”**
   - Google 全系（`.google.com` 的 `SID`/`__Secure-1PSID`、`accounts.google.com` 的 `LSID`/`__Host-1PLSID`、`gemini.google.com` 的 `OSID` 与高频轮换的 `__Secure-1PSIDTS`/`SIDCC`）要求同站点全套 Cookie 签名严格成套。
   - **v1.3.0** 默认以 `(userContextId, baseDomain)` 为原子单元整组替换并自动清理 Zen 内残留的未登录冲突旧项；即使选择 `newer` 模式，也按**整站最高活跃时间**整组判定，绝不拆散同一站点的 Cookie 组合。
3. **去 Slop 化原生工程风可视化工作台（`--gui` 与 `sites` 子命令）**
   - 采用克制的暖石纸（Light）与哑光碳黑（Dark）双主题单屏工作台设计（零 Emoji 堆砌、零渐变卡片与弹窗干扰），支持 `/` 键快捷搜索域名/子域/Cookie/Local Storage 键名、`Shift + 点击` 区间连选、两步式内联回滚确认，以及免钥匙串秒扫全部站点状态。
4. **隔离只读快照 + macOS 原生 `CommonCrypto` 解密 + Chromium v24 域名哈希校验**
   - 严格对齐 Ardia `sqlite.rs` 与 `chromium_secrets.rs`：只读临时目录快照不触碰 Arc 实时文件；按需通过 `ctypes` 调用 macOS `libSystem.B.dylib` `CCCrypt` 解密 `v10` AES-128-CBC，校验并剥离 Chromium `meta.version >= 24` 的 32 字节 `SHA-256(host_key)` 前缀，退出即清零内存密钥。
5. **Arc 多 Profile / Space ↔ Zen 容器自动对齐 & SHA-256 完整备份回滚**
   - 内置纯 Python `mozLz4` 解码器对齐 Zen 容器（`^userContextId=N`）与 CHIPS 分区（`^partitionKey=%28https%2C...%29`）；每次写入前自动备份 `cookies.sqlite`、`containers.json`、`storage.sqlite` 及所有涉及的 `Local Storage` 站点目录，支持一键无损 `rollback`。

## 快速开始

```bash
git clone https://github.com/0-V-linuxdo/arc2zen-cookies.git
cd arc2zen-cookies

# 方式 A（推荐）：启动本地可视化迁移工作台 (127.0.0.1)
# 也可在 Finder 中直接双击 `启动可视化站点迁移面板.command`
/usr/bin/python3 arc2zen_cookies.py --gui

# 方式 B：终端免钥匙串查看站点目录（同时列出 Cookie 与 Local Storage 凭证站点）
/usr/bin/python3 arc2zen_cookies.py sites --only-auth

# 方式 C：命令行导入指定站点（默认整站原子覆盖 + 同步迁移 Local Storage）
/usr/bin/python3 arc2zen_cookies.py import --domain google.com,youtube.com,telegram.org,discord.com --include-session --dry-run
/usr/bin/python3 arc2zen_cookies.py import --domain google.com,youtube.com,telegram.org,discord.com --include-session --quit-zen -y

# 方式 D：免钥匙串单独迁移 Local Storage（如 Telegram Web / Discord）
/usr/bin/python3 arc2zen_cookies.py import --no-cookies --domain telegram.org,discord.com --quit-zen -y

# 一键回滚到最近一次备份（同时恢复 Cookie、Local Storage 与容器配置）
/usr/bin/python3 arc2zen_cookies.py rollback --quit-zen
```

## 兼容性说明（Google DBSC 硬件绑定会话与并发连接）

- **Google / Gemini 硬件绑定会话（DBSC）**：Chromium 147+（Arc 1.147+）在部分 Google 账号登录时会启用绑定 macOS Secure Enclave 硬件私钥的 `Device Bound Session Credentials`，其硬件私钥不可跨浏览器导出。整站原子覆盖会修复因新旧凭证撕裂导致的立即掉线；若你的 Arc Google 会话启用了 DBSC，约 15–30 分钟 `__Secure-1PSIDTS` 轮换到期后如仍提示验证，只需在 Zen 内正常登录一次 Google，Google 即会下发持久有效的非 DBSC 标准 Firefox 会话。
- **避免双浏览器同时在线**：Telegram Web 的 `MTProto` 密钥与 Google 的滚动 `SIDCC` 均检测多端并发复用，导入后建议关闭 Arc 对应标签页再打开 Zen 使用。

## 运行测试

```bash
/usr/bin/python3 test_arc2zen_cookies.py
```

## 开源协议

本项目基于 [GNU General Public License v3.0 (GPL-3.0)](./LICENSE) 协议开源。
