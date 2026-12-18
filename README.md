# arc2zen-cookies — Arc → Zen 浏览器 Cookie / Local Storage / Firebase IDB 跨内核迁移工具 (v1.4.0)

对照 **[Ardia Browser (`ardia-browser/ardia`)](https://github.com/ardia-browser/ardia)** 的开源 Rust 导入子系统实现，专为解决 **Zen Browser 1.24b+ 原生 Arc 导入器不迁移站点登录态**而编写的零依赖跨内核存储迁移工具。

无需 `pip` 安装任何第三方包，直接使用 macOS 自带 `/usr/bin/python3`（或双击目录内的 `启动可视化站点迁移面板.command`）即可运行。

## 核心能力 (v1.4.0)

1. **三层跨内核会话迁移：HTTP Cookies + DOM `Local Storage` (LSNG) + Firebase `IndexedDB`**
   - **Telegram Web (`/k/` & `/a/`) / Discord / SPA 免钥匙串直通**：内置零依赖纯 Python **Chromium LevelDB 解析器**与 Snappy 编解码器，将 Arc `Local Storage/leveldb` 无损转换为 Zen 的 **Gecko LSNG**（`storage/default/<origin>/ls/data.sqlite` Schema v80 + `.metadata-v2` + `storage.sqlite` 配额缓存刷新）；自动回填 Telegram WebK/WebA 双客户端共享密钥并在整站覆盖时清理 Zen 侧残留的未登录 `tt-data` 缓存。
   - **Firebase Auth (`firebaseLocalStorageDb`) 专项 IndexedDB 合成**：内置 **Chromium IndexedDB LevelDB + Blink v21 (`0xFE` Trailer / `FF 11 01` Blob / `FF 11 02` Snappy) + V8 `ValueDeserializer`** 解析器与 **Gecko `HashName` 21 字符交错文件名 + SpiderMonkey `StructuredClone v9` + Snappy** 原生写入器，直接恢复把 `firebase:authUser:*` 存在 IndexedDB 中的现代 Web 应用登录态。
2. **零误伤跨内核 WAF 脏指纹自动剥离（防首次打开 403 卡盾）**
   - 默认自动剥离绑定 Chromium UA / TLS JA4 指纹的瞬态反爬通行证（Cloudflare `cf_clearance`/`__cf_bm`/`_cfuvid`/`cf_chl_*`、Akamai `_abck`/`ak_bmsc`、阿里云 `acw_sc__v2`、AWS `aws-waf-token`、DataDome、PerimeterX、Imperva），并清理 Zen `moz_cookies` 中残留的旧 WAF 盾，同时严格保留 `CF_Authorization`、`oai-did`、`anthropic-device-id`、`deviceTokenTW`、`datr`、`bili_jct`、`ct0` 等授信设备与 CSRF 凭证（可通过 `--keep-waf-cookies` 关闭）。
3. **整站原子覆盖（Site-Cohort Atomic Replace）& SSO 关联主域自动联动**
   - 默认以 `(userContextId, baseDomain)` 为原子单元整组替换并清理 Zen 残留冲突旧项，根治 Google / Gemini 等多凭证站点“新旧撕裂”；内置 `chatgpt.com ↔ openai.com`、`google.com ↔ youtube.com`、`kimi.com ↔ kimi.ai`、`claude.ai ↔ anthropic.com`、`x.com ↔ twitter.com` 等 19 组 SSO 关联主域自动联动（可通过 `--no-sso-link` 关闭）。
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
