# 三套可以分开的复核

## 1　一般逆命题

[本次原题检查](review/general.txt)重新编译了奇偶两题实际需要的 91 个本地兼容模块，起始缓存数为 0。先在只导入 Mathlib 的独立文件中展开原命题，再在不同的进程编译实际证明，最后将证明直接应用到原命题。两支的公理报告都只含 `propext`、`Classical.choice` 和 `Quot.sound`。

本轮使用经过版本核对的现有上游编译对象。另从既有审阅归档检查了原始模板、91 个本地模块与 14,599 个上游依赖的记录。**本轮没有重新从零编译全部 14,599 个上游模块。** [上游构建摘要](problems/Tunnell/verification/bsd-434.txt)来自既有验证。归档的两份模板 JSON 中保留了原题的空证明位，实际 Lean 声明由 [TunnellBoth.lean](problems/Tunnell/standalone/TunnellBoth.lean) 给出。发布版利用两个原模板的 SHA-256 比对，省去私人交接包。

| 依赖 | 版本 |
|---|---|
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| [OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) | `25d68c071b4859f800ddbe07a3d51f37830104d2` |

进入 `problems/Tunnell`，运行 `python -B -X utf8 tools/check_elaborated.py` 可离线重建并核对两个题面。若要编译，使用以下布局。

- `TUNNELL_434` 指向单独工作目录。在其下准备 `mathlib4`，检出表中的 Mathlib 版本和对应 Lake 依赖缓存。
- `TUNNELL_434_TOOLCHAIN` 指向 4.34.1 的安装根目录。将固定版的 OpenAI math Git 仓库检出到前述工作目录的 `oaigit`，保留 Git 对象。外部源码、缓存和可执行文件不在本仓库内。
- 使用新目录时依次运行下列命令。若已有上游对象，可用 `TUNNELL_434_BSD_OUT` 指向其编译根目录并跳过上游构建。不要混用 4.36.0 的对象。

~~~text
python -B -X utf8 tools/bsd_sources.py
python -B -X utf8 tools/build_434.py --local --strict --jobs 1 --threads 2 CountsCentral
python -B -X utf8 tools/build_434.py --jobs 1 --threads 2
python -B -X utf8 tools/check_elaborated.py --lean --threads 2
~~~

## 2　有界充分性与实际证书

[独立包](problems/Tunnell/bounded/README.md)保留自己的文件清单。从 `problems/Tunnell/bounded` 运行下列命令。首条只需要 Python。后续步骤需要网络或本地就绪的依赖。可在匹配且已固定的 Mathlib 环境直接执行最后一条检查。

~~~text
python -B -X utf8 tools/check_table_bundle.py
lake update
lake exe cache get
lake env python -B -X utf8 tools/check_table_bundle.py --lean
~~~

[本轮重放](review/bounded.txt)在 Lean 4.36.0 上重新编译八个模块，核对 0 至 10001 的精确输出，在 Mathlib 基础上重放 923 个定理，新增公理和跳过的定理均为 0。有限计算说明 5742 个正例确有三角形。要断定其余 4258 个确无三角形，还要使用[必要性方向](problems/Tunnell/standalone/RankUpper.lean)。

## 3　补充结果和数值

仓库根目录下，令 `PREP_LEAN_PROJECT` 指向含 `.lake/packages` 的 Lean 4.36.0 工程，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。按需用 `REPLAY_BIN` 指向对应的 Lean bin 目录。以下最后一条会在空目录内编译 [8 个补充入口及其 135 个本地文件](review/supplement.txt)，其中有关秩的条件推论保留其明示前提。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_coefficients.py
python -B -X utf8 problems/Tunnell/tools/descent_examples.py
python -B -X utf8 problems/Tunnell/tools/triangle_steps.py --self-test
python -B -X utf8 tools/check_supplement.py --jobs 2
~~~

[数值结果](review/numerical.txt)包括 5742 次证书往返及等面积迭代、百万范围的系数重算和三类素数障碍。每组结果的范围分别记录。平台验收、外部定理的首创性和独立同行评议均不属于这些运行记录。
