# 已有 Lean 证明的具体等分构造与部分判据情形

此篇 AI 证明稿汇集已完成 Lean 形式化的具体正多边形等分构造与部分判据情形, 原有归属已分别标在下面. 以下正多边形的分割均指由有限个实心闭多边形组成的同一原型各作一次允许整份反射的平面保距变换, 使所得各份内部两两不交且闭覆盖目标正多边形, 其中原型允许不连通.

在滑移反射与比例族构造方面, 对满足 $1 \leqslant s \leqslant 4$ 的整数 $s$ 与任意正整数 $t$, 正五边形均可分成 $5(2s + 1)t^2$ 份, 且原型连通并具有连通内部, 形式化证明见 [PentagonGlide.lean](../RegularDissection/PentagonGlide.lean) 中的 `Glide.Five.copies` 与 `pentagon_glide`. 该滑移反射构造依据 Fedor Kuyanov 的 [正五边形十五等分](https://www.facebook.com/photo/?fbid=122205450044597369&set=pcb.122205450134597369) 及同族结果, 此处仅提供对应的 Lean 证明.

对任意整数 $d \geqslant 3$, 正 $2d$ 边形可分成 $3d$ 份, [RadiusThree.lean](../RegularDissection/RadiusThree.lean) 中的 `Whole.three_to_two` 调用 [RadiusData.lean](../RegularDissection/RadiusData.lean) 按 $d$ 的奇偶性给出两种原型证明. 其中 $d$ 为偶数时的正 $4m$ 边形分 $6m$ 份已有 [4454aa 的构造](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md), 正十二边形分十八份可参阅 [Kuyanov](https://www.facebook.com/photo/?fbid=122205450062597369&set=pcb.122205450134597369), 本处仅核验具体原型的保距运动.

对任意正整数 $t$, 正 $6t$ 边形可分成 $10t$ 份, [Seven.lean](../RegularDissection/Seven.lean) 的 `Seven.explicit_dissection` 对 [SevenData.lean](../RegularDissection/SevenData.lean) 中的七块坐标作了直接证明, 同一组保距运动另有 [WholeSeven.lean](../RegularDissection/WholeSeven.lean) 给出的验证. 对同一族参数, Libra (yingqi-z20) 的[五格棋盘构造及证书](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/octagon/sector/README.md)给出另一种分割, 每份由 270 个闭三角形组成. 该结果不含最优性声明, 在 $t = 1$ 时另有 [Kuyanov 例](https://kvantik.com/issue/pdf/2025-05.pdf#page=11).

在单实例与有界份数判据方面, [正十二边形九等分](../dodecagon/README.zh-CN.md) 由 [TwelveNine.lean](../Euler/TwelveNine.lean) 中的 `Twelve.twelve_nine` 给出证明.

对满足 $n \geqslant 3$ 与 $2 \leqslant k \leqslant 14$ 的整数 $n, k$, 令 $g = \gcd(n, k)$, 若 $g$ 含奇素因子, $4$ 不整除 $k / g$ 且欧拉函数满足 $\varphi(n) \leqslant 2\varphi(2g)$, 则正 $n$ 边形有 $k$ 等分, 证明见 [Small.lean](../Euler/Small.lean) 中的 `at_most_fourteen`. 该结果仅涵盖 [欧拉函数判据](totient.md) 的一部分, 后者的完整范围仍为 AI 证明稿.

此外, [PairFlat.lean](../RegularDissection/PairFlat.lean) 中的 `by_pairs_with_lines` 提供了实用的拼合工具, 在核对对边时允许加入共线辅助三角形, 这些辅助三角形不参与真实覆盖.

以上各项均为在 Colab 环境中按文件编译通过的 Lean 源码, 使用版本为 Lean 4.37.1. 在公开库根目录可执行 `bash Euler/check.sh` 依次检查以上各项. 该脚本刚完成整理, 公开库整套源码尚未回放, 相关证明亦未完成独立审稿.
