<p align="center">
  <img src="assets/luma-logo.png" width="144" height="144" alt="Luma">
</p>

<h1 align="center">Luma</h1>

<p align="center">
  Computer algebra and interactive graphing for the <strong>Casio fx-9750GIII and fx-9860GIII</strong>
</p>

<p align="center">
  <a href="https://github.com/forestigeromit/Luma/releases/download/v7.55/Luma.g1a"><strong>Download Luma 7.55</strong></a>
  · <a href="#features">Features</a>
  · <a href="#examples">Examples</a>
  · <a href="#install">Install</a>
  · <a href="#中文说明">中文说明</a>
  · <a href="#license">GPL-3.0-only</a>
</p>

Luma runs entirely on the calculator. Find a derivative, plot it alongside the original function, then move between their intersections on the same 128 × 64 screen.

| Symbolic derivative | Curve intersection | Parametric surface |
| :---: | :---: | :---: |
| ![Derivative of x³ + sin(x)](assets/derivative.png) | ![Sine and its derivative meet near x = π/4](assets/intersection.png) | ![A wireframe torus](assets/torus.png) |

*Luma 7.55 running in the fx-9750GIII emulator.*

## Features

- **Exact and decimal results.** Enter fractions, powers, radicals and matrices in textbook notation. Select an answer in the history and press **S↔D** to switch between exact and decimal forms where available.
- **Calculus.** Take higher derivatives, evaluate one-sided limits and find antiderivatives. Definite integrals support variable bounds, parameters and some improper integrals. Luma can also evaluate integrals numerically.
- **Special functions.** Work with the error functions `erf` and `erfi`, the sine, cosine and exponential integrals, and the gamma, polygamma and zeta functions.
- **Algebra and equations.** Factor multivariate polynomials, find exact or approximate roots and solve equations or systems over the reals and complex numbers.
- **Linear algebra.** Row-reduce a matrix, compute its inverse or characteristic polynomial, find eigenvectors and obtain a Jordan form and a corresponding basis.
- **Series and transforms.** Evaluate finite sums and selected infinite sums and products. Find Taylor and Laurent coefficients and residues. Work with Fourier series, continuous and discrete Fourier transforms, Laplace transforms and their inverses.
- **Interactive graphs.** Overlay Cartesian, polar, implicit and parametric curves. Trace points, locate intersections, rotate 3D surfaces and inspect space curves.
- **Reusable calculations.** Define functions such as `f(x):=x^2+1`, recall earlier results with `Ans` and save variables, functions, graph definitions and history when you exit with **MENU**.

## Examples

Use radians and unassigned variables for these examples. The input column shows the order of the fields in each calculator template.

| Task · 功能 | Input · 输入 | Result · 结果 |
| --- | --- | --- |
| Gaussian integral · 高斯函数积分 | `int(exp(-x^2),x)` | `sqrt(pi)*erf(x)/2` |
| Parameter and convergence · 含参反常积分 | `int(exp(-a*x),x,0,inf)` | `piece(a>0,1/a,inf)` |
| Numerical integration · 数值积分 | `int(exp(sin(x)),x,0,1)` | ≈ 1.6318696084 |
| Limit · 极限 | `limit((sin(x)-x)/x^3,x,0)` | `-1/6` |
| Infinite sum · 无穷级数 | `sum(1/k^2,k,1,inf)` | `pi^2/6` |
| Residue · 留数 | `residue(exp(z)/z^3,z,0)` | `1/2` |
| Laplace transform · 拉普拉斯变换 | `laplace(sin(t),t,s)` | `1/(s^2+1)` for Re(s) > 0 |
| Factorization · 多元分解 | `factor(x^2+2*x*y+y^2)` | `(x+y)^2` |
| Complex system · 复方程组 | `csolve([x+y=2,x-y=2*i],[x,y])` | `[1+i,1-i]` |
| Jordan form · 约旦标准形 | `jordan([[2,3],[0,2]])` | `[[2,1],[0,2]]` |

The second example uses a real parameter. The integral converges to `1/a` when `a > 0` and diverges to positive infinity otherwise. A message such as `No primitive rule` means that Luma could not find an antiderivative. It does not settle whether one exists.

## Install

1. Back up your calculator files. Connect the calculator by USB and choose USB Flash mode.
2. Copy `Luma.g1a` to the top level of storage. Allow some extra space for saved history.
3. Safely eject the drive, unplug the cable and launch **Luma** from the main menu.

Press **SHIFT + MENU**, then **6** to check the version. Before upgrading, exit with **MENU** and back up any existing `LUMA0.HIS`, `LUMA1.HIS`, `LUMA.LOG` and `LUMA.SD` files together. [Release notes and SHA-256 checksums](https://github.com/forestigeromit/Luma/releases/tag/v7.55)

### Try two built-in examples

Start each example on a blank line in radians. In a function list, **EXE** inserts a template and **SHIFT + EXE** loads a worked input.

1. **Evaluate a definite integral.** Press `OPTN → 2 → 1`, then press the right arrow once to highlight **Definite integral**. Press **SHIFT + EXE**, then **EXE**. The integral of `sin(x)` from 0 to π evaluates to 2.
2. **Rotate a torus.** Press `OPTN → 4 → 3` to insert **Draw**. Inside it press `OPTN → 4 → 2`, move down twice to **Parametric surface**, press **SHIFT + EXE**, then **EXE** twice. Rotate with the arrow keys or press **F3** to trace a point.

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

Luma 是运行在卡西欧 **fx-9750GIII 和 fx-9860GIII** 黑白屏计算器上的计算机代数系统。你可以在计算器上求出函数的导数，把原函数和导函数叠加到同一张图里，再用光标逐个查看交点。

### 主要功能

| 功能 | 在计算器上可以做什么 |
| --- | --- |
| 数学输入与精确计算 | 按照书写习惯输入分数、根式、上下标和矩阵。选中历史答案后按 **S↔D**，可在支持的精确形式与小数之间切换。 |
| 微积分 | 求高阶导数、定点导数和单侧极限。求不定积分、变上限定积分及部分含参积分和反常积分，也可做数值积分。 |
| 特殊函数 | 支持误差函数 `erf`、虚误差函数 `erfi`、正弦积分、余弦积分、指数积分，以及伽马、多伽马和黎曼 ζ 函数。 |
| 多项式与方程 | 分解一元或多元多项式，求精确根或近似根，解实数域和复数域中的方程及方程组。 |
| 线性代数 | 做矩阵行化简、求逆、求特征多项式和特征向量，也可计算约旦标准形与相应的基。 |
| 级数与变换 | 计算有限和、部分无穷级数与连乘，提取泰勒和洛朗展开系数，求留数。支持傅里叶级数、连续和离散傅里叶变换、拉普拉斯变换及相应逆变换。 |
| 二维与三维绘图 | 绘制直角坐标图、极坐标图、隐式曲线和参数曲线。二维图可叠加、追踪和求交，三维图可旋转曲面、查看空间曲线上的坐标。 |
| 自定义函数与历史 | 定义 `f(x):=x^2+1` 后，输入 `f(3)` 得到 10。用 `Ans` 调用上一结果，按 **MENU** 正常退出时保存历史、变量、函数和图形定义。 |

[查看十个输入与结果示例](#examples)。例如 `int(exp(-a*x),x,0,inf)` 的答案随实参数 a 变化。当 a 大于 0 时积分为 `1/a`，其余情况发散到正无穷。若求不定积分时出现 `No primitive rule`，仅表示 Luma 未找到原函数。

### 安装与试用

1. 先备份计算器文件，连接 USB 并选择 U 盘模式。
2. 将 [Luma.g1a](https://github.com/forestigeromit/Luma/releases/download/v7.55/Luma.g1a) 复制到存储盘根目录，留出保存历史记录的空间。
3. 安全弹出并断开 USB，在主菜单打开 **Luma**。按 **SHIFT + MENU**，再按 **6** 查看版本。升级前请按 **MENU** 正常退出，并一起备份已有的 `LUMA0.HIS`、`LUMA1.HIS`、`LUMA.LOG`、`LUMA.SD`。

在弧度模式下，从空白输入行试试两个内置例题。功能列表中按 **EXE** 插入空模板，按 **SHIFT + EXE** 调出示例。

- **计算定积分**。依次按 `OPTN → 2 → 1`，再按一次 **→** 选中 **Definite integral**。按 **SHIFT + EXE**，再按 **EXE**，得到正弦函数从 0 到 π 的积分值 2。
- **旋转圆环面**。按 `OPTN → 4 → 3` 插入 **Draw**，在括号内按 `OPTN → 4 → 2`，向下两次选中 **Parametric surface**。按 **SHIFT + EXE** 后连按两次 **EXE**，就能看到上图的圆环面。用方向键旋转，按 **F3** 追踪坐标。

从源码构建时，请按[构建说明](#build-on-linux-or-wsl)准备工具链，设置 `CASROOT` 并在 Linux 或 WSL 下运行 `./build.sh`。生成的安装文件位于 `dist/Luma.g1a`。

## License

Luma's original source code is licensed under the [GNU General Public License, version 3 only](LICENSE). Third-party components retain their respective licenses. See the [third-party notices](THIRD_PARTY_NOTICES.txt).

Luma 的原创源代码采用 [GNU 通用公共许可证第 3 版](LICENSE)，仅适用第 3 版。第三方组件沿用各自的许可，详见[第三方声明](THIRD_PARTY_NOTICES.txt)。

`SPDX-License-Identifier: GPL-3.0-only`
