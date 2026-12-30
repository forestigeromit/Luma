# Luma 7.55

Luma is a computer algebra system for the monochrome Casio **fx-9750GIII** and **fx-9860GIII**. It runs on the calculator and supports symbolic and numerical integration, limits, series, polynomial algebra, equation solving, matrices and graphing.

**[Download Luma.g1a](https://github.com/forestigeromit/Luma/releases/download/v7.55/Luma.g1a)** · [Release notes and checksums](https://github.com/forestigeromit/Luma/releases/tag/v7.55) · [中文说明](#中文说明)

## Install

1. Back up your calculator files. Connect the calculator by USB and choose USB Flash mode.
2. Copy `Luma.g1a` to the top level of storage. Allow some extra space for saved history.
3. Safely eject the drive, unplug the cable and launch **Luma** from the main menu.

Try `1+2` and press **EXE**. The result should be `3`. Press **AC**, then **SHIFT → MENU → 6** to check the version. The add-in can create local history files named `LUMA0.HIS`, `LUMA1.HIS`, `LUMA.LOG` and `LUMA.SD`. Keep your own history files separate from the application.

## Build on Linux or WSL

Use Bash, Python 3, CMake, Make and the [fxSDK](https://git.planet-casio.com/Lephenixnoir/fxsdk) toolchain for the monochrome target. The 7.55 build used these versions.

| Component | Version | Revision |
| --- | --- | --- |
| sh-elf-gcc | 13.2.0 | |
| fxSDK | 2.11.0 | `09e2cf5` |
| [gint](https://git.planet-casio.com/Lephenixnoir/gint) | 2.11.0 | `badbd0f` |
| [fxlibc](https://git.planet-casio.com/Vhex-Kernel-Core/fxlibc) | 1.5.1 | `e2f458f` |
| [OpenLibm for SH](https://git.planet-casio.com/Lephenixnoir/OpenLibm) | 0.7.5-sh3eb-2 | `9828d2e3` |

Set `CASROOT` to the directory containing the SDK's `prefix/` and `src/` directories. Keep the matching OpenLibm source at `$CASROOT/src/OpenLibm-git`. The build checks the library archive and source hashes before applying size optimizations. Other compiler or library versions may exceed the size limit.

```sh
export CASROOT="$HOME/.local/share/cas9860-sdk"
./build.sh
```

The script checks the entry address and the project size limit in [cas3/g1a-limit.txt](cas3/g1a-limit.txt), then writes `dist/Luma.g1a`. The header includes the build time, so rebuilds can have a different SHA-256. For redistribution, include the [third-party notices](THIRD_PARTY_NOTICES.txt).

## 中文说明

Luma 是为卡西欧 fx-9750GIII 和 fx-9860GIII 黑白屏计算器开发的计算机代数系统，可在计算器上进行符号与数值积分、极限、级数、多项式运算、方程求解、矩阵运算和绘图。

1. 先备份计算器文件，连接 USB 并选择 U 盘模式。
2. 将 [Luma.g1a](https://github.com/forestigeromit/Luma/releases/download/v7.55/Luma.g1a) 复制到存储盘根目录，留出保存历史记录的空间。
3. 安全弹出并断开 USB，在主菜单打开 **Luma**。输入 `1+2` 后按 **EXE**，应得到 `3`。按 **AC** 清空，再按 **SHIFT → MENU → 6** 查看版本。

从源码构建时，请按上表准备工具链，设置 `CASROOT` 并在 Linux 或 WSL 下运行 `./build.sh`。生成的安装文件位于 `dist/Luma.g1a`。
