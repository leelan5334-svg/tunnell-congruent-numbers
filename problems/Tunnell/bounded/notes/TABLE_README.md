# 同余数查表与有界证明

这是只含 1 到 10,000 有界结果的精简包。查询只需 Python 3.11 或更新版本。用 Lean 复核时需要指定版本的 Mathlib。包内没有预编译对象、账号信息或外部 BSD 工程。

## 查面积

在解压目录运行以下命令。也可以将 `python` 换成本机的 Python 路径。

```powershell
python -B -X utf8 tools/area_lookup.py 6 24 34 157 2833 60000
python -B -X utf8 tools/area_lookup.py --full 157
python -B -X utf8 tools/area_lookup.py --json 24 25 10001
python -B -X utf8 tools/check_table_bundle.py
```

例如 \(24=2^2\cdot 6\)。先对 6 计数，两个表示数均为 0。将 \(3,4,5\) 的三边放大两倍得到 \(6,8,10\)。如果直接对 24 套用要求无平方因子的公式，两个表示数会变成 0 和 8，得到错误的判断。

- 返回三角形时，程序用精确分数重新核对正性、勾股关系与面积。长分数可加 `--full` 完整显示。JSON 用十进制字符串保留大整数。
- 若 \(2T_1=T_2\) 不成立，查询仅报告这两端的算术结果。这份有界证明本身不能排除该面积的全部有理三角形。
- 对更大的输入，若 \(n=s^2m\) 且无平方因子部分 \(m\le10000\)，程序可以利用同一张表缩放，否则明确返回未覆盖。命令行最多接受 1,024 位十进制整数。

## 证明覆盖了什么

[原题的两个有界版本](../audit/FiniteTenThousand.lean)把全称量词限于 \(n\le 10000\)，其余数学条件与原题相同。另有平方倍数推论。[可执行查询](../audit/TableTenThousand.lean)对每个范围内的输入都验证平方分解、核心无平方因子和计数测试，并证明恰好 5,742 次返回正有理三边。[四个表示数](../standalone/PackedCounts.lean)来自有序且带符号的整数三元组，零只算一次。

[整数证书表](../verification/complete-areas.tsv.gz)的候选来自本地参数搜索、整数筛选和 [LMFDB 同余数曲线表](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers)的公开有理点。Lean 通过整数等式核对每组候选，证明本身不以数据库正确为前提。两版编译还逐个比较了实际输出与证书中每条边的分子和分母。表中字段依次为输入、无平方因子部分、三个证书整数、三边和来源。

## 用 Lean 从源码检查

精简包根目录提供 Lean 4.36.0 和固定 Mathlib 的 Lake 配置。首次准备依赖需要网络和足够的磁盘空间。如果已有对应的 Mathlib 环境，也可以直接在它提供的 Lean 搜索路径中执行最后一条命令。

```powershell
lake update
lake exe cache get
lake env python -B -X utf8 tools/check_table_bundle.py --lean
```

程序按依赖顺序编译八个模块，检查每个指定定理的公理报告，运行查表函数并核对边界，然后用 Lean 内核在 Mathlib 基础上重放八个模块。普通模式只核对打包清单、已记录的证据和有理数运算。它不会触发下载，也不会重新编译。

两版分别有[4.36 编译记录](../verification/table-436.txt)、[4.34.1 编译记录](../verification/table-434.txt)、[4.36 内核重放](../verification/replay-table-436.txt)和[4.34.1 内核重放](../verification/replay-table-434.txt)。记录只覆盖本包所述的有界结果。一般情形与平台导入问题见完整接手包。
