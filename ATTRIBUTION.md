# 使用许可与署名

**Tunnell 判据与有理直角三角形**　[tunnell-congruent-numbers](https://github.com/leelan5334-svg/tunnell-congruent-numbers)　·　[项目首页](README.md)　·　[引用信息](CITATION.cff)

本项目允许为任何目的使用、修改和分享下列原创材料，包括商业用途。请按所用材料遵守相应许可。转载或改编时，请注明项目名称、仓库链接和修改状态。下列示例便于复制，具体义务以各许可原文为准。

| 材料 | 适用许可 |
|---|---|
| 原创程序、脚本、构建配置及 Lean 形式化证明源代码 | [Apache License 2.0](LICENSE) |
| 原创论文及其排版源文件、文字证明、图表、说明文档和原创数据汇编中可授权的部分 | [Creative Commons 署名 4.0 国际许可](legal/CC-BY-4.0.txt) |
| 另有来源或授权的材料 | 沿用相应上游条款，见下方来源说明 |

## 转载或改编论文、图表及说明

原样转载可直接保留这一行。

> Tunnell 判据与有理直角三角形（tunnell-congruent-numbers），<https://github.com/leelan5334-svg/tunnell-congruent-numbers>，未修改，依据 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 共享。

改编时可参照下例，把改动说明换成实际情况。

> 改编自《Tunnell 判据与有理直角三角形》（tunnell-congruent-numbers），<https://github.com/leelan5334-svg/tunnell-congruent-numbers>，已修改（将正文译为英文并重绘图表），原作采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

请按媒介合理保留适用的署名、已有改动说明、版权和免责声明，并附上原作链接与许可文本或链接。请勿暗示原项目为改编版背书。

## 分发代码或 Lean 证明

原样分发可使用第一行，改动后可使用第二行并替换示例。

~~~text
tunnell-congruent-numbers | https://github.com/leelan5334-svg/tunnell-congruent-numbers | 未修改 | Apache-2.0
tunnell-congruent-numbers | https://github.com/leelan5334-svg/tunnell-congruent-numbers | 已修改（调整了验证脚本的输出格式） | Apache-2.0
~~~

随分发附上 [Apache-2.0 全文](LICENSE)，按其第 4 条保留适用声明和 [NOTICE](NOTICE) 中的相关署名信息。每个修改过的文件都应显著注明改动。上面的一行署名不能单独替代这些步骤。

## 第三方材料

- [原题模板](problems/Tunnell/templates)和[有界版模板](problems/Tunnell/bounded/templates)来自 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)，题面依照 [Formal Conjectures 的 CongruentNumber.lean](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Wikipedia/CongruentNumber.lean) 重述。原项目的署名与许可见 [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures#licensing) 和 [Goldbach 的许可](problems/Tunnell/compatibility/LICENSE-Goldbach.txt)。模板中的空证明位用于核对题面。
- 兼容性代码涉及 [OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) 和 Mathlib。请保留文件内的原作者与改动说明，参见 [OpenAI 许可](problems/Tunnell/compatibility/LICENSE-OAI.txt)、[Mathlib 许可](problems/Tunnell/compatibility/LICENSE-Mathlib.txt)和[兼容性改动记录](problems/Tunnell/compatibility/changes434.json)。
- 部分三角形证书使用了 [The LMFDB Collaboration 的同余数曲线表](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers)提供的候选点。详见[逐行来源说明](problems/Tunnell/notes/AREA_SOURCES.md)和 [LMFDB 引用说明](https://www.lmfdb.org/citation)。

这些许可只适用于本项目有权授权的部分。已有第三方署名和许可继续有效。对依法无需取得许可即可使用的数学事实、思想、方法和其他内容，本项目不另加限制。

## Attribution in English

Please credit **tunnell-congruent-numbers**, link to https://github.com/leelan5334-svg/tunnell-congruent-numbers and indicate whether you made changes. For example, use “Unmodified” or “Modified — translated the text and redrew the figures”. These examples add no conditions to the licenses.

Original code and Lean proofs use [Apache-2.0](LICENSE). Distribute the license, retain applicable notices including the relevant [NOTICE](NOTICE) credits, and mark modified files prominently. Original papers, figures and documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Keep applicable credits, license information and prior change notices. Third-party material retains its own terms.
