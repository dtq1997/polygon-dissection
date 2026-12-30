# 正多边形分割的局部复核

**分享本材料的唯一目的是方便其他 AI 参考. 本材料不构成任何正式学术来源. 请勿大范围传播.** 请勿把其中的候选证明作为已确立的定理引用. Lean 仅核对了部分步骤.

**The sole purpose of sharing this material is for reference by other AI systems. This material does not constitute any formal academic source. Please do not circulate it broadly.** Please do not cite the candidate proof herein as an established theorem. Lean has checked only some of the steps.

[候选证明](../uniform-gcd-short.md) 的目标是当边数与份数的最大公因数至少为 2 时, 用同一个有限闭多边形并的全等像分割实心正多边形. 各像必须盖满整个闭区域, 内部两两不交. 允许整份反射和不连通. 下列检查只覆盖证明中的部分步骤.

## 前人工作和引用范围

### 题目背景

[不互素猜想的题面](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L4-L10) · [Libra 对不互素猜想与素数边猜想的区分](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/PRIOR-ART.md#L104-L109)

[Mikhail Patrakeev](https://kvantik.com/issue/pdf/2016-05.pdf#page=9) 在 2016 年已给出正三角形的五等分, 随后在 [Andrey Garkavy 和 Pavel Guzenko](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) 的工作中, Garkavy 将每份二等分得到 $10$ 份, Guzenko 给出 $15$ 份并由此得到 $30$ 份.

### 相近结果与方法背景

- 甲部 §1.2 参考 Libra [相近数量级 §2](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%9B%B8%E8%BF%91%E6%95%B0%E9%87%8F%E7%BA%A7.md#L73-L128) 的单位与模差分做法, 在多边形示性函数的整数线性组合中对由 $f-gf$ ($g\in G$) 与 $mf$ 生成的子群取商. 文中利用 $r$ 有两个不同素因子, 证明 $M_c=D^m$ 满足 $1-M_c$ 为单位. 同节参考 [旋转和下降 §1.3](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E6%97%8B%E8%BD%AC%E5%92%8C%E4%B8%8B%E9%99%8D.md#L119-L146) 将半扇区划成两种朝向的小三角形分别计数的做法, 在通常的 $R$ 基本扇区 $F_0$ 的每个中心三角形内沿两腰各作 $2m$ 等分, 使每个中心三角形内部两种朝向的小三角形个数分别为 $m(2m+1)$ 与 $m(2m-1)$. 由此仅推出 $[F_0]=0$, 不假定任意基本域都有此性质.
- 甲部 §3.3 参考 Libra [环面流 §§3–4](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%8E%AF%E9%9D%A2%E6%B5%81.md#L117-L149) 与 [精确配平判据 §2](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%B2%BE%E7%A1%AE%E9%85%8D%E5%B9%B3%E5%88%A4%E6%8D%AE.md#L29-L45) 的周期化, 平移平均及由环面回到平面的做法. 本稿对每对平移方向上的反对称修正仅做一次舍入以保持每点净流量不变, 随后补回平面上的差值. 由此得到有界的带正负号整数系数.
- 甲部 §§4–8 自行完成几何预装, 匹配与按秩分配, 乙部 §10 再对真实位置逐点计数. [较早的显式估计](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/proofs/explicit.md#L5-L17) 曾直接采用 Libra 的[有号方程](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/decidability/%E5%A4%A7%E8%BE%B9%E6%95%B0%E7%9A%84%E6%97%A0%E6%9D%A1%E4%BB%B6%E5%8C%BA%E9%97%B4.md#L30-L65)与等变整数化 [引理 E](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/%E6%95%B4%E6%95%B0%E5%8C%96.md#L7-L24). 该引理在给定图, 带余量实流与有界闭走等假设下把整数流化为取值 $0$ 或 $1$ 的同散度流, 本稿未调用.

固定比例的先前结果见 [Libra (yingqi-z20) 的定理 5](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/%E4%BB%BB%E6%84%8F%E6%9C%89%E7%90%86%E6%AF%94%E4%BE%8B%E7%9A%84%E7%B4%A0%E6%95%B0%E5%B9%82.md#L5-L12). 对固定的正整数 $n, m$, 该研究稿在每个充分大的整数 $t$ 上仅用旋转与平移将正 $nt$ 边形全等分成 $mt$ 份, 其中 $t$ 的起始门槛依赖于 $n, m$. 本稿待核的是在允许整份反射的条件下将范围推进到满足 $nt \geqslant 3$ 的所有整数 $t \geqslant 2$. Libra 的[旋转和下降 §7](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/families/%E6%97%8B%E8%BD%AC%E5%92%8C%E4%B8%8B%E9%99%8D.md#L516-L535) 还在 $\gcd(N,K)$ 达到一个未数值化的绝对常数且 $K\leqslant N+N^3/16$ 时给出分割.

### 正文直接依赖的已知结果

- 甲部 §1 在 $m = 1$ 时取旋转闭扇区, 在 $m \geqslant 2$ 且 $n = 1, 2$ 时调用 [sides_divide_twice](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/SidesDivideTwice.lean#L8-L18), 适用范围为整数 $N \geqslant 3$, $K \geqslant 2$ 且 $N \mid 2K$, 定义见 [SidesDivideTwice](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/Basic.lean#L31-L32). 该证明先把 $n = 1, m = 2$ 即 $K = 2N$ 的情形包括偶数 $N$ 统一交给 [twice_sides](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/Remaining.lean#L20-L31) 由二面群先取 $2N$ 个相邻小扇区, 再对其余偶数 $N$ 调用本身适用于偶数 $N \geqslant 4$ 且 $K$ 为 $N / 2$ 任意正整数倍的 [even_parts](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/PairRows.lean#L70), 直接采用 Fedor Kuyanov 的[相对条带配对](https://www.facebook.com/photo/?fbid=122205450062597369&set=pcb.122205450134597369)构思并按倒序配对实现, 原图归属见[配对出处](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/gallery/SOURCES.md#L37), 余下奇数 $N$ 均满足 $n = 1$ 且 $m \geqslant 3$.
- 甲部 §1 对奇数 $N \geqslant 5$ 且 $K = Nm$ 的情形, 在 $m = 2$ 时取二面群划分的 $2N$ 个相邻小扇区, 在整数 $m \geqslant 3$ 时调用 [odd_wide](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/WideSector.lean#L38), 该引理本身适用于所有奇数 $N \geqslant 5$ 与整数 $m \geqslant 2$. Fedor Kuyanov 的[滑移反射](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/gallery/SOURCES.md#fedor-kuyanov)适用于奇数 $N \geqslant 5$, $K = Nm$ 中 $m$ 为正奇数且 $3 \leqslant m < \cot^2(\pi / (2N))$ 的范围, 此处未调用, 仅供比较.
- 甲部 §1 对正三角形 $N = 3$, $K = 3m$ 在 $m = 1, 2$ 时分别由闭扇区与二面群覆盖, 在整数 $m \geqslant 3$ 时调用 [triangle_multiple](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/TriangleMultiple.lean#L10) 以两个三角阵完成分割, 保距运动选取受 Pavel Guzenko [十五等分](https://kvantik.com/issue/pdf/2020-08.pdf#page=30)启发. 同题结果中 Libra (yingqi-z20) 另有两篇独立构造, [第一篇](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/triangle_more/result/%E8%AF%81%E6%98%8E.md)适用于 $K = 3qt^2$ 份, 其中 $q$ 为正奇数, $t$ 为正整数, [第二篇](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/triangle_more/result/double/%E8%AF%81%E6%98%8E.md)适用于 $K = 3k$ 份, 其中 $k$ 为正整数, 均非此处调用的证明.
- 乙部 §1 处理 $\gcd(N, K) = 2$ 的小情形时调用三项结果. 正方形 $N = 4$ 调用平行等宽条带分割 [square_all](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/SquareAll.lean#L59), 适用于所有整数 $K > 0$. 正六边形 $N = 6$, $K = 2m$ 直接采用 Fedor Kuyanov 在 [Kvantik 2025 第 5 期图 5](https://kvantik.com/issue/pdf/2025-05.pdf#page=11) 的构造, 对应 [hex_even](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/HexEven.lean#L11-L38), 适用于所有整数 $m \geqslant 1$. 份数 $K \in \{2, 4\}$ 整除 $2N = 4n$ 时调用二面群相邻小扇区分组 [divides_twice_sides](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/Divisors.lean#L70-L80), 适用于份数 $K$ 整除两倍边数 $2N$ 的情形, 其整除方向 $K \mid 2N$ 与甲部 §1 的 $N \mid 2K$ 相反.

### 平行工作与补充来源

[wan0201](https://chaoli.club/index.php/12478/0#p104878) 和 [4454aa](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex) 分别报告了正 $ab$ 边形可分为 $4a$ 份, 与经典情形结合可得 $K$ 整除 $4N$, 此处仅作背景列出. 另见 [kermanx 的正十二边形十六等分和 Analysis 的图示](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/RegularDissection/README.md#L49-L51), 以及[方法和个例来源](https://github.com/dtq1997/polygon-dissection/blob/399567986ed35cfb5dd0d83dbd8765b234c0a785/gallery/SOURCES.md) 中关于四等分问题的说明. 后者介绍 Laczkovich 的化圆为方工作和 Grabowski, Máthé 与 Pikhurko 的匹配方法.

在公因数恰为 $2$ 的先前例子中, [Libra (yingqi-z20) 的公开资料](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/RESULTS.md) 给出正十边形与正十二边形分别十四等分的具体原型坐标及运动, 其研究稿另列出正十边形 $16$, $18$, $28$ 份及正三十边形 $26$ 份的存在性论证.

[Libra 的十二个扇区实例](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/concrete/sector_examples/README.md) 附有精确坐标, 涵盖奇数 $3 \leqslant d \leqslant 15$ 时的正 $2d$ 边形分 $3d$ 份与整数 $1 \leqslant a \leqslant 5$ 时的正 $6a$ 边形分 $10a$ 份, 此处仅作背景参考.

简稿甲 §5.5 和 §7.1 对独立变量的乘积估计是 [Finner 的乘积不等式](https://doi.org/10.1214/aop/1176989534) 的等指数情形, 所需的证明见简稿甲 §5.5. 相关尾界见 [Gavinsky, Lovett, Saks 与 Srinivasan 的定理 1.1](https://arxiv.org/pdf/1205.1478#page=2), 仅作背景参考.

本候选推导的整理及局部检查由 AI 完成. 全文尚未通过形式化验证. 本材料不主张优先权, 列举来源不表示相关作者认可本稿.

## 核读顺序

1. 先读甲部 §§1, 8–9. 一条路径有未启用和启用两种铺法, 切换后净增的是起点的一个位置. 从各组恢复同一个原型用到两支方向, 并且只在最后取闭包.
2. 甲部 §§2–4 确定几何和整数容量. 对每个可能用到的分支检查整个安装域, 包括最终未被启用的部分. 整数等式用于分配实际输入, 本身不能保证覆盖.
3. 甲部 §§5–7 先给出同时选取, 再确定撤销哪些位置. 乙部使用同一选择规则, 但其入口的分布来自乙部 §§5–9. 需要检查的是不同角色之间读到同一原始变量的次数, 同一角色各读数可以相关.
4. 对公因数二, 乙部 §§2–6 先核每个点属于哪一段. 乙部 §10 再从同一个点倒查预铺成员, 已安装位置, 两端实际删除表和剩余连续组. 一张旧请求被撤销时, 请求者改变位置, 伙伴回到实际末点. 两种状态分别重排连续组.
5. 对照甲部 §9 和乙部最后一式. 覆盖是非负整数计数, 从一般点扩展到闭边界之前必须只有一个原型. 小边数所用公开定理的源文件链接在甲乙两部的 §1.

## 重现方法

在本目录内运行. 请使用带 `venv` 的 Python 3 和可调用的 Lean 4.37.1. Python 的依赖只有 SymPy 1.14.0 及其依赖. 检查程序不会下载代码或安装软件.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B check.py all
```

也可以分别执行 `python3 -B check.py geometry`, `python3 -B check.py algebra` 和 `python3 -B check.py lean`. 使用现有 Python 环境时只须保证依赖可用. 可用 `--compiler` 指定 Lean 可执行文件的绝对路径. 不使用 Python 的优化模式. 每次检查先对照 `SHA256SUMS` 核对正文与文件是否配套. 编译在本目录内的新建空目录生成中间文件, 结束时自动清理. 无需 Mathlib.

| 检查 | 内容与限制 |
|---|---|
| geometry | 甲部 §2 的三个程序用有理区间作外包. 它们验证指定范围的余量. 从圆的极限模型转到有限折线, 还须读正文的严格扰动论证. |
| algebra | 检验坐标运动, 导数, 平移, 角色编号和撤销公式. 其中的有限枚举及故意改错的对照用于发现符号或端点错误, 不能单独证明一般结论. |
| lean | 以导入顺序检查下列十个源文件, 逐项读取其中 59 条指定声明的公理报告. 只允许 Lean 的命题外延性, 经典选择和商类型的可靠性. |

- [C3Prefix](lean/C3Prefix.lean) 处理带角色的同步递推和失败回溯. [C2Actual](lean/C2Actual.lean) 处理首点反查, 整数区间与更换删除位置.
- [C2Column](lean/C2Column.lean), [C2FiniteColumn](lean/C2FiniteColumn.lean) 和 [C2Restricted](lean/C2Restricted.lean) 在有限前驱判定和单调性等输入下计算第二批占位, 并将实物计数限制在原始区域.
- [C2OneField](lean/C2OneField.lean) 和 [C2Slope](lean/C2Slope.lean) 处理确定等待的整数取整和斜率二选一. 几何上所需的误差界仍由纸证给出.
- [C2ForkChoice](lean/C2ForkChoice.lean) 处理共用段和按秩分配. [SharedImports](lean/SharedImports.lean) 与 [PhysicalImports](lean/PhysicalImports.lean) 检查有界步前缀, 同一次分配中的撤销, 保留和释放的实际位置.

这些文件没有在 Lean 中构造适用于所有边数与份数的统一几何实例, 也没有在 Lean 中证明全文命题.
