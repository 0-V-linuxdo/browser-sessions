# chromium2firefox-sessions — Chromium → Firefox/Gecko 跨内核完整登录会话迁移工具 (v2.0.0)

> 原项目名 `arc2zen-cookies`；自 v2.0.0 起正式升级为 **Chromium 全家族 → Firefox/Gecko 全家族** 跨内核完整登录会话迁移工作台（保留 `arc2zen_cookies.py` 兼容入口与 `--arc` / `--zen` CLI 参数别名）。

对照 **[Ardia Browser (`ardia-browser/ardia`)](https://github.com/ardia-browser/ardia)** 的开源 Rust 导入子系统架构实现，无需 `pip` 安装任何第三方依赖，直接使用系统自带 Python 3（macOS `/usr/bin/python3`，或双击目录内的 `启动可视化站点迁移面板.command`）即可运行。

## 支持的浏览器矩阵

- **来源浏览器（Chromium / Blink / V8 家族自动发现）**：
  **Google Chrome**、**Arc**（自动提取 `StorableSidebar.json` Spaces）、**Brave**、**Microsoft Edge**、**Helium**、**Dia**、**Vivaldi**、**Chromium**（以及任意通过 `--source <path>` 指定的自定义 `User Data` 目录）。
- **目标浏览器（Firefox / Gecko / SpiderMonkey 家族自动发现）**：
  **Mozilla Firefox**、**Zen Browser**（自动对齐 `zen-sessions.jsonlz4` Workspaces 容器）、**Floorp**、**LibreWolf**、**Waterfox**（以及任意通过 `--target <path>` 指定的 Gecko 配置目录）。

## 核心能力 (v2.0.0)

1. **三层跨内核登录态无损迁移：HTTP Cookies + DOM `Local Storage` (LSNG) + Firebase `IndexedDB`**
   - **HTTP Cookies（macOS 原生 `CommonCrypto` 解密 + Gecko Schema 16 毫秒精度）**：只读隔离临时快照（不锁定运行中的来源浏览器），`ctypes` 直调 macOS `libSystem` `CCCrypt` 解密 `v10` AES-128-CBC 并严格校验 Chromium `meta.version >= 24` 的 32 字节 `SHA-256(host_key)` 域绑定前缀；自动适配 Firefox 142+ / Zen 的毫秒级 `expiry`、`SAMESITE_UNSET (256)`、多账户容器（`^userContextId=N`）与 CHIPS 分区（`^partitionKey=%28https%2C...%29`）。
   - **DOM `Local Storage`（LevelDB → Gecko LSNG）与 Telegram 双端归一**：纯 Python Chromium LevelDB + Snappy 解析器直写 Gecko `storage/default/<origin>/ls/data.sqlite`（Schema v80）+ `.metadata-v2` + `storage.sqlite` 配额缓存刷新；自动在 Telegram Web `/k/` (`account1`) 与 `/a/` (`user_auth` / `dc` / `dc1..5_auth_key`) 之间双向补齐密钥，并在整站覆盖时清理陈旧 `tt-data` 缓存。
   - **Firebase Auth (`firebaseLocalStorageDb`) 跨引擎 IndexedDB 合成**：内置 Chromium IndexedDB LevelDB + Blink v21（`0xFE` Trailer / `FF 11 01` Blob / `FF 11 02` Snappy）+ V8 `ValueDeserializer` 解码器，自动合成为 Firefox/Zen 原生 Gecko IndexedDB（`HashName` 21 字符首尾交错文件名、Schema v432、同级 `.files/` 目录及原始 Snappy 压缩的 SpiderMonkey `JSStructuredClone v9`）。
2. **零误伤跨内核瞬态 WAF 指纹自动剥离（防首次访问 403 卡盾）**
   - 默认自动剥离绑定 Chromium TLS JA4 / UA 指纹的瞬态反爬票据（Cloudflare `cf_clearance` / `__cf_bm` / `_cfuvid` / `cf_chl_*`、Akamai `_abck` / `ak_bmsc`、阿里云 `acw_sc__v2`、AWS `aws-waf-token`、DataDome、PerimeterX、Imperva）并清理目标库残留旧盾，同时 100% 保留 `CF_Authorization`、`oai-did`、`anthropic-device-id`、`_gh_sess`、`datr`、`bili_jct`、`ct0` 等持久设备信任与 CSRF 凭证（可用 `--keep-waf-cookies` 关闭）。
3. **整站原子覆盖（Site-Cohort Atomic Replace）& 双层 SSO 关联主域自动联动**
   - 默认以 `(userContextId, baseDomain)` 为原子单元整组替换并清理旧残余凭证，根治 Google / Gemini 等多 Cookie 站点新旧时间戳撕裂；内置 `chatgpt.com ↔ openai.com`、`google.com ↔ youtube.com`、`kimi.com ↔ kimi.ai`、`claude.ai ↔ claude.com`、`x.com ↔ twitter.com` 等 19 组一级 SSO 域簇自动联动（可用 `--no-sso-link` 关闭）。
4. **全视口自适应瑞士工程风可视化工作台（`--gui` 与 `sites` 子命令）**
   - 暖石纸（Light）与哑光碳黑（Dark）双主题单屏桌面视口设计（零 Emoji、零渐变、列表区自适应撑满全屏高度无底部留白），顶部直接下拉切换**来源 Chromium 浏览器**与**目标 Firefox/Gecko 浏览器**，支持 `/` 键搜索、`Shift + 点击` 区间连选与两步式 SHA-256 完整备份一键回滚。

## 快速开始

```bash
git clone https://github.com/0-V-linuxdo/chromium2firefox-sessions.git
cd chromium2firefox-sessions

# 方式 A（推荐）：启动本地可视化会话迁移工作台 (127.0.0.1)
# macOS 用户也可在 Finder 中直接双击 `启动可视化站点迁移面板.command`
/usr/bin/python3 chromium2firefox_sessions.py --gui

# 方式 B：指定任意 Chromium 来源浏览器与 Firefox/Gecko 目标浏览器免钥匙串查看登录站点
/usr/bin/python3 chromium2firefox_sessions.py --source chrome --target firefox sites --only-auth
/usr/bin/python3 chromium2firefox_sessions.py --source arc --target zen sites --only-auth

# 方式 C：命令行一键迁移指定站点（自动联动 SSO 关联域 + 剥离瞬态 WAF 指纹）
/usr/bin/python3 chromium2firefox_sessions.py --source arc --target zen import --domain google.com,chatgpt.com,telegram.org --include-session --dry-run
/usr/bin/python3 chromium2firefox_sessions.py --source arc --target zen import --domain google.com,chatgpt.com,telegram.org --include-session --quit-target -y

# 方式 D：免钥匙串单独迁移 Local Storage & Firebase IndexedDB（如 Telegram Web / Discord / Firebase 应用）
/usr/bin/python3 chromium2firefox_sessions.py --source arc --target zen import --no-cookies --quit-target -y

# 一键无损回滚到最近一次 SHA-256 快照备份（同时恢复 Cookies、LSNG、IndexedDB 与容器配置）
/usr/bin/python3 chromium2firefox_sessions.py --target zen rollback --quit-target
```

## 兼容性说明

- **向后兼容入口**：旧脚本名 `arc2zen_cookies.py` 与参数 `--arc` / `--zen` / `--zen-profile` / `--arc-profile` / `--quit-zen` 均完整保留，历史备份目录 `arc2zen-cookie-backups` 与新目录 `c2f-session-backups` 均可自动识别回滚。
- **Google DBSC 与 Windows `v20` 说明**：macOS 与 Linux 下全系 Chromium `v10`/`v11` 钥匙串加密均可完整解密；Windows 下 Chrome/Edge 127+ 若启用了 `v20` App-Bound 加密，工具会自动识别并在统计报告中标注跳过。若部分 Google 账号启用了硬件绑定会话（DBSC），在目标浏览器内重新登录一次即可获得持久非硬件绑定的标准 Firefox 会话。

## 运行测试

```bash
/usr/bin/python3 test_chromium2firefox_sessions.py
```

## 开源协议

本项目基于 [GNU General Public License v3.0 (GPL-3.0)](./LICENSE) 协议开源。
