# 正 $6t$ 边形在 $3$ 不整除 $t$ 时的 $2mt$ 等分

本文为 AI 撰写的数学证明稿, 尚未完成全定理的 Lean 形式化.

## 1. 定理陈述与统一反向运动归约

平面上的一个实心闭多边形是指某个有界开多边形的闭包, 其内部非空且闭包等于自身. 本文证明如下分割定理.

**定理 1.** 设 $m$ 与 $t$ 为正整数且 $3 \nmid t$. 任意给定的闭正 $6t$ 边形都可以分割为 $2mt$ 份全等图形. 具体而言, 存在平面上由有限个实心闭多边形之并构成的原型集 $Q$ 以及 $2mt$ 个平面等距变换 $\widetilde{\Phi}_1, \ldots, \widetilde{\Phi}_{2mt}$, 这里允许 $Q$ 不连通且允许等距变换包含整体反射, 使得各份 $\widetilde{\Phi}_s(Q)$ 在 $1 \leqslant s \leqslant 2mt$ 时的内部两两不交, 且全部 $2mt$ 份的并集恰好等于该闭正 $6t$ 边形.

当 $m = 5$ 时, Libra (yingqi-z20) 的[五格棋盘构造及证书](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/octagon/sector/README.md)对所有正整数 $t$ 都适用, 包括 $3 \mid t$ 的情形.

我们将欧氏平面 $\mathbb{R}^2$ 等同于复平面 $\mathbb{C}$, 两点 $z_1, z_2 \in \mathbb{C}$ 的欧氏内积记为 $z_1 \cdot z_2 = \operatorname{Re}(\bar{z}_1 z_2)$. 令 $n = 6t$, $\theta = \pi / (3t) = 2\pi / n$, 并取本原 $6t$ 次单位根

$$
r = \mathrm{e}^{\mathrm{i}\theta} = \mathrm{e}^{\pi\mathrm{i}/(3t)}.
$$

记 $S$ 为复共轭反射 $S(z) = \bar{z}$. 考虑由旋转 $r^3 = \mathrm{e}^{\pi\mathrm{i}/t}$ 与反射 $S$ 生成的二面体群 $H = \langle r^3, S \rangle$. 由于 $r^3$ 的阶为 $2t$ 且 $S r^3 S^{-1} = r^{-3}$, 群 $H$ 的阶为 $|H| = 4t$, 其全部元素为

$$
H = \big\{ r^{3i},\ r^{3i}S \ \big|\ 0 \leqslant i < 2t \big\}.
$$

无论 $t$ 为奇数或偶数, 中心反演 $-I$ 都等于 $r^{3t} = (r^3)^t$, 因此总有 $-I \in H$. 在群 $H$ 中取子集

$$
C = \big\{ r^{3i},\ r^{3i}S \ \big|\ 0 \leqslant i < t \big\}.
$$

由于 $-r^{3i} = r^{3(i+t)}$ 且 $-(r^{3i}S) = r^{3(i+t)}S$, 当 $i$ 遍历 $0, 1, \ldots, t-1$ 时, $i+t$ 恰好遍历 $t, t+1, \ldots, 2t-1$. 因此 $|C| = 2t$, 且 $H$ 分解为无交并 $H = C \sqcup (-C)$. 此处仅要求 $C$ 是对合 $h \mapsto -h$ 在 $H$ 上的一个代表集, 完全不需要 $C$ 构成子群.

在全部 $6t$ 个有向单位向量 $\{r^j \mid 0 \leqslant j < 6t\}$ 中, 称指数满足 $3 \mid j$ 的方向 $r^j$ 为缺步方向, 称指数满足 $3 \nmid j$ 的方向 $r^j$ 为可用方向. 全体可用方向组成的集合恰为 $r$ 在 $H$ 作用下的轨道, 记作可用步集

$$
V = H r = \big\{ r^j \ \big|\ 0 \leqslant j < 6t,\ 3 \nmid j \big\}.
$$

事实上, $r^{3i} r = r^{3i+1}$ 且 $r^{3i} S(r) = r^{3i-1}$, 当 $0 \leqslant i < 2t$ 时模 $6t$ 恰遍历全部不被 $3$ 整除的余数. 故 $|V| = 4t$, 且由 $-I \in H$ 知 $V = -V$. 记 $V$ 在整系数下张成的平面加法子群为

$$
\Lambda = \sum_{U \in V} \mathbb{Z} U.
$$

下面验证条件 $3 \nmid t$ 蕴含 $\Lambda = \mathbb{Z}[r]$. 因 $3 \nmid t$, 必有 $t \equiv 1 \pmod 3$ 或 $t \equiv -1 \pmod 3$. 对任意满足 $3 \mid j$ 的整数 $j$, 整数 $j + t$ 与 $j - t$ 均不被 $3$ 整除, 从而 $r^{j+t} \in V$ 且 $r^{j-t} \in V$. 同时由 $t\theta = \pi / 3$ 可得

$$
r^{j+t} + r^{j-t} = r^j (r^t + r^{-t}) = 2\cos(\pi / 3) r^j = r^j.
$$

这表明每一个缺步方向 $r^j$ 都是 $V$ 中两个可用步之和, 因而所有 $6t$ 次单位根均属于 $\Lambda$, 即 $\Lambda = \mathbb{Z}[r]$.

设 $\mathcal{Q}_N$ 是一个中心在原点, 各边方向分别为 $r^j$ 且各边外法向分别为 $\mathrm{i} r^j$ ($0 \leqslant j < 6t$) 的闭正 $6t$ 边形, 具体边长将在下节随尺度参数 $N$ 取定. 由于 $H$ 保持边方向集合 $\{r^j \mid 0 \leqslant j < 6t\}$ 与外法向集合 $\{\mathrm{i} r^j \mid 0 \leqslant j < 6t\}$ 不变, $H$ 是 $\mathcal{Q}_N$ 的等距对称群的子群. 设 $\mathcal{Q}_N^\circ \subset \mathcal{Q}_N$ 是 $\mathcal{Q}_N$ 的一个 $H$ 不变稠密开子集, 满足 $H(\mathcal{Q}_N^\circ) = \mathcal{Q}_N^\circ$ 且 $\overline{\mathcal{Q}_N^\circ} = \mathcal{Q}_N$, 它与外框之差 $\mathcal{Q}_N \setminus \mathcal{Q}_N^\circ$ 包含于平面上有限条直线的并集 $\mathcal{H} \subset \mathbb{R}^2$ 内, 且 $\mathcal{Q}_N^\circ$ 避开 $\mathcal{Q}_N$ 的所有边界直线以及 $H$ 中全部 $2t$ 个反射 $r^{3i}S$ ($0 \leqslant i < 2t$) 的固定镜轴, 因而也不含原点 $0$, 此处无须要求 $\mathcal{Q}_N^\circ$ 恰好等于直线并集 $\mathcal{H}$ 在 $\mathcal{Q}_N$ 中的补集. 称 $\mathcal{Q}_N^\circ$ 中的点为一般点. 因为 $H$ 中非平凡旋转在原点外无不动点, 而 $H$ 中反射的不动点全在各自固定镜轴上从而不在 $\mathcal{Q}_N^\circ$ 内, 所以每个一般点 $z \in \mathcal{Q}_N^\circ$ 在 $H$ 中的稳定子均为平凡群 $\{I\}$, 其 $H$ 轨道 $H z$ 恰含 $4t$ 个互不相同的点且整个轨道包含在 $\mathcal{Q}_N^\circ$ 内.

现在说明如何利用统一反向运动将定理 1 归约为一般点轨道代表的直条划分. 假设对每个可用步 $U \in V$, 存在由 $\mathcal{Q}_N^\circ$ 中有限个两两不交的有界开凸多边形之并构成的首点集 $P_U \subset \mathcal{Q}_N^\circ$, 使得当 $U$ 遍历 $V$ 且整数 $i$ 遍历 $0 \leqslant i < m$ 时, 平移集族 $\{P_U + iU \mid U \in V,\ 0 \leqslant i < m\}$ 两两不交, 它们的无交并

$$
\mathcal{R} = \bigsqcup_{U \in V} \bigsqcup_{i = 0}^{m - 1} (P_U + iU)
$$

全部落在 $\mathcal{Q}_N^\circ$ 内, 且与 $\mathcal{Q}_N^\circ$ 的每一个 $H$ 轨道恰好相交于一点. 换言之, $\mathcal{R}$ 是 $\mathcal{Q}_N^\circ$ 在 $H$ 作用下的一个完整轨道代表集, 并且 $\mathcal{R}$ 被无重地划分为若干条步向属于 $V$ 且长度为 $m$ 的等距点列 $p, p + U, \ldots, p + (m-1)U$, 下文称这种长度为 $m$ 的等距点列为 $m$ 点直条.

对每个 $U \in V$, 由 $V = H r$ 可固定选取一个群元 $g_U \in H$ 使得 $g_U(U) = r$. 对任意正整数 $m \geqslant 1$, 不分 $m$ 的奇偶性, 统一定义开原型集为

$$
Q^\circ = \bigcup_{U \in V} \Big( g_U(P_U) \cup \big( -g_U(P_U + (m - 1)U) \big) \Big),
$$

并取 $2mt$ 个平面等距变换为

$$
\Phi_{c, j}(z) = c(z + jr),\qquad c \in C,\quad 0 \leqslant j < m.
$$

我们来严格验证 $Q^\circ$ 定义式中的各个开集分片两两不交, 且 $2mt$ 个开集 $\Phi_{c, j}(Q^\circ)$ 两两不交并恰好覆盖 $\mathcal{Q}_N^\circ$. 对任意 $U \in V$, $p \in P_U$ 及 $\varepsilon \in \{0, 1\}$, 记

$$
x_{U, p}^{(0)} = g_U(p),\qquad x_{U, p}^{(1)} = -g_U\big(p + (m - 1)U\big).
$$

设存在两组参数使得 $x_{U_1, p_1}^{(\varepsilon_1)} = x_{U_2, p_2}^{(\varepsilon_2)}$. 令 $q_1 = p_1 + \varepsilon_1(m - 1)U_1 \in \mathcal{R}$, $q_2 = p_2 + \varepsilon_2(m - 1)U_2 \in \mathcal{R}$, 以及 $h_1 = (-1)^{\varepsilon_1} g_{U_1} \in H$, $h_2 = (-1)^{\varepsilon_2} g_{U_2} \in H$. 上述等式即为 $h_1(q_1) = h_2(q_2)$, 亦即 $q_2 = (h_2^{-1} h_1)(q_1)$. 因为 $q_1, q_2 \in \mathcal{R}$ 位于同一个 $H$ 轨道, 而 $\mathcal{R}$ 在每个 $H$ 轨道中仅含一个点, 必有 $q_1 = q_2$. 又因 $q_1 \in \mathcal{Q}_N^\circ$ 在 $H$ 中的稳定子平凡, 由 $(h_2^{-1} h_1)(q_1) = q_1$ 推出 $h_1 = h_2$. 若 $m \geqslant 2$, 在无交并分解 $\mathcal{R} = \bigsqcup_{U \in V} \bigsqcup_{i=0}^{m-1} (P_U + iU)$ 中比较 $q_1 = q_2$ 所在的层指标 $\varepsilon_1(m-1), \varepsilon_2(m-1) \in \{0, m-1\}$, 必有 $\varepsilon_1(m-1) = \varepsilon_2(m-1)$, 由 $m - 1 \neq 0$ 得 $\varepsilon_1 = \varepsilon_2$, 进而得 $U_1 = U_2$ 且 $p_1 = p_2$. 若 $m = 1$, 则 $q_1 = p_1$ 且 $q_2 = p_2$, 由无交并 $\mathcal{R} = \bigsqcup_{U \in V} P_U$ 得 $U_1 = U_2$ 且 $p_1 = p_2$, 再代入 $h_1 = h_2$ 即 $(-1)^{\varepsilon_1} g_{U_1} = (-1)^{\varepsilon_2} g_{U_1}$ 得 $\varepsilon_1 = \varepsilon_2$. 这证明了 $Q^\circ$ 中的全体点 $x_{U, p}^{(\varepsilon)}$ 随 $(U, p, \varepsilon)$ 两两不同, 故 $Q^\circ$ 是有限个两两不交的有界开凸多边形之并.

再考察 $\Phi_{c, j}$ 在 $Q^\circ$ 上的作用. 因 $g_U \in H$ 是固定原点的实线性正交变换且 $g_U(U) = r$, 对任意 $c \in C$ 与 $0 \leqslant j < m$ 有

$$
\Phi_{c, j}\big(x_{U, p}^{(0)}\big) = c\big(g_U(p) + j g_U(U)\big) = (c g_U)(p + jU),
$$

以及

$$
\Phi_{c, j}\big(x_{U, p}^{(1)}\big) = c\big(-g_U(p + (m - 1)U) + j g_U(U)\big) = (-c g_U)\big(p + (m - 1 - j)U\big).
$$

任取 $\mathcal{Q}_N^\circ$ 中的一点 $w$. 由 $\mathcal{R}$ 的轨道代表性质, $w$ 所在的 $H$ 轨道中有唯一一点 $q \in \mathcal{R}$, 且 $q$ 唯一地表示为 $q = p + iU$, 其中 $U \in V$, $p \in P_U$, $0 \leqslant i < m$. 因为 $H = C \sqcup (-C)$ 且右乘 $g_U \in H$ 是群 $H$ 上的双射, 群 $H$ 也分解为无交并 $H = (C g_U) \sqcup ((-C) g_U)$. 再因 $q \in \mathcal{Q}_N^\circ$ 的 $H$ 稳定子平凡, 存在唯一的 $h \in H$ 使得 $w = h(q)$. 若 $h \in C g_U$, 则存在唯一的 $c \in C$ 使得 $h = c g_U$, 此时 $w$ 唯一地由 $(c, j) = (c, i)$ 作用于 $x_{U, p}^{(0)} \in Q^\circ$ 得到. 若 $h \in (-C) g_U$, 则存在唯一的 $c \in C$ 使得 $h = -c g_U$, 此时 $w$ 唯一地由 $(c, j) = (c, m - 1 - i)$ 作用于 $x_{U, p}^{(1)} \in Q^\circ$ 得到. 即使在 $m$ 为奇数且 $i = m - 1 - i$ 的中点层情形下, 这两族点也分别来自 $Q^\circ$ 中互不相交的两部分 $x_{U, p}^{(0)}$ 与 $x_{U, p}^{(1)}$, 绝不会发生重合. 反之, 上述两式表明对每个 $c \in C$ 与 $0 \leqslant j < m$, $\Phi_{c, j}(Q^\circ)$ 中的每一点都是某个 $q \in \mathcal{R}$ 在某个 $H$ 元素下的像, 因而落在 $\mathcal{Q}_N^\circ$ 中. 至此我们证明了 $2mt$ 个开集 $\Phi_{c, j}(Q^\circ)$ ($c \in C$, $0 \leqslant j < m$) 两两不交, 且它们的并集恰好等于 $\mathcal{Q}_N^\circ$.

当 $m = 1$ 时, 所需的 $1$ 点直条划分仅需一个由有限个开凸多边形组成的 $H$ 轨道代表集. 取任意固定边长如边长为 $2$ 的中心在原点的闭正 $6t$ 边形 $\mathcal{Q}_1$. 二面体群 $H = \langle r^3, S \rangle$ 由旋转角 $\pi / t$ 与实轴反射生成, 其 $2t$ 条反射镜轴将平面绕原点均匀分为 $4t$ 个顶角为 $\pi / (2t)$ 的开扇形区域. 取其中一个基本开扇形与 $\mathcal{Q}_1$ 内部的交集

$$
P_r = \big\{ \rho \mathrm{e}^{\mathrm{i}\varphi} \in \operatorname{int}(\mathcal{Q}_1) \ \big|\ \rho > 0,\ 0 < \varphi < \pi / (2t) \big\},
$$

并令其余 $U \in V \setminus \{r\}$ 的 $P_U = \varnothing$. 集合 $P_r$ 本身是一个非空有界开凸多边形, 除去上述镜轴与 $\mathcal{Q}_1$ 边界直线后, $P_r$ 恰从 $\mathcal{Q}_1^\circ$ 的每个 $H$ 轨道中选出唯一代表. 代入 $g_r = I$ 与上述 $m = 1$ 的公式, 开原型 $Q^\circ = P_r \sqcup (-P_r)$ 为一对对顶开凸多边形, 经 $c \in C$ 共 $2t$ 个等距变换作用即单重覆盖 $\mathcal{Q}_1^\circ$, 再按本文第 9 节取闭包并相似缩放即得 $m = 1$ 时定理 1 的完整证明. 因此, 从第 2 节至第 8 节我们固定整数 $m \geqslant 2$, 专门构造尺度充分大的正 $6t$ 边形 $\mathcal{Q}_N$ 上一般点 $H$ 轨道代表的 $m$ 点直条划分.

## 2. 三维线段和的上表面投影与代表面分类

固定整数 $m \geqslant 2$. 我们用三维空间 $\mathbb{R}^3 = \mathbb{R}^2 \times \mathbb{R}$ 中有限条线段的 Minkowski 和及其上表面正投影来剖分正 $6t$ 边形.

先直接处理小参数 $t = 1$ 即闭正六边形的情形. 当 $t = 1$ 时, $n = 6$, $\theta = \pi / 3$, $r = \mathrm{e}^{\pi\mathrm{i}/3}$, $H = \{\pm I, \pm S\}$. 此时缺步方向仅有 $r^0 = 1$ 与 $r^3 = -1$ 这两个共线相反方向, 其余四个方向 $\pm r, \pm r^2$ 全属于可用步集 $V$. 取尺度 $N = m$. 对全部 $6$ 个有向单位向量 $U \in \{r^j \mid 0 \leqslant j < 6\}$, 在 $\mathbb{R}^3$ 中各放置一条三维线段 $I_U = [0, N(U, 1)]$, 令 $\mathcal{M}_1 = \sum_U I_U \subset \mathbb{R}^3$ 为这 $6$ 条线段的 Minkowski 和. 在水平面 $\mathbb{R}^2$ 上, $\mathcal{M}_1$ 的正投影是 $6$ 条长均为 $N$ 的平面线段 $[0, NU]$ 的 Minkowski 和. 每对相反方向合并为长 $2N$ 的对称线段 $[-NU, NU]$, 三个方向互成 $\pi / 3$ 角, 故其水平投影是一个中心在原点且边长为 $2N$ 的闭正六边形 $\mathcal{Q}_N$.

取紧凸多面体 $\mathcal{M}_1$ 的上表面, 即对每个 $x \in \mathcal{Q}_N$ 取竖截线 $(\{x\} \times \mathbb{R}) \cap \mathcal{M}_1$ 的最高点 $(x, \psi_1(x))$. 凹分段仿射函数 $\psi_1$ 图像的各个二维面具有朝上的外法向量 $(-z, 1)$, 其中 $z \in \mathbb{R}^2$. 这些二维面在 $\mathbb{R}^2$ 上的正投影是有限个闭凸多边形, 内部两两不交且并集为 $\mathcal{Q}_N$. 固定其中一个二维上面, 生成线段 $[0, N(U, 1)]$ 在该面内自由变化当且仅当法向量与该线段垂直, 即 $(-z, 1) \cdot (U, 1) = 0$, 亦即 $z \cdot U = 1$. 其余生成线段当 $z \cdot U < 1$ 时强制取起点 $0$, 当 $z \cdot U > 1$ 时强制取终点 $N(U, 1)$. 由于二维面至少包含两个不平行的自由方向, 而直线 $\{w \in \mathbb{R}^2 \mid z \cdot w = 1\}$ 与单位圆 $|w| = 1$ 至多交于两点, 该二维上面必恰由一对不平行的单位向量 $U_1, U_2$ 自由张成, 其水平投影是边长为 $N$ 的闭菱形 $F = x_0 + [0, N U_1] + [0, N U_2]$, 其中基点 $x_0 = \sum_{z \cdot U > 1} N U$, 且由 $z \cdot U_1 = 1$ 知 $z \neq 0$.

群 $H$ 通过水平作用 $(x, x_3) \mapsto (hx, x_3)$ 保持生成线段族 $\{I_U\}$ 不变, 从而保持 $\mathcal{M}_1$ 及其上表面不变, 置换各块菱形投影面. 在菱形面族的每个 $H$ 轨道中固定选取一块代表面 $F$. 对任意一般点 $w \in \mathcal{Q}_N^\circ$, $w$ 落在唯一的某块菱形面内部, 将该面映回其轨道代表面 $F$ 的群元素恰构成稳定子 $\operatorname{Stab}_H(F)$ 的一个陪集, 因此 $w$ 的 $H$ 轨道落在 $F$ 内部的点集恰好构成一个完整的 $\operatorname{Stab}_H(F)$ 轨道. 若 $h \in \operatorname{Stab}_H(F)$, 则 $h$ 保持 $F$ 对应的三维上面不变, 必保持其唯一朝上法向量的水平分量 $z \neq 0$ 不变, 即 $hz = z$. 因旋转 $-I$ 无非零不动向量, $\operatorname{Stab}_H(F)$ 或者为平凡群 $\{I\}$, 或者为二元反射群 $\{I, h_0\}$, 其中 $h_0 \in \{S, -S\}$.

若 $\operatorname{Stab}_H(F) = \{I\}$, 由于缺步方向仅有共线的 $\pm 1$, 不平行的两自由方向 $U_1, U_2$ 中至少有一个属于 $V$, 不妨设 $U_1 \in V$. 因 $N = m$, 去掉边界后开菱形 $\{x_0 + x U_1 + y U_2 \mid 0 < x < m,\ 0 < y < m\}$ 按整数网格线 $x \in \{1, \ldots, m-1\}$ 切开, 首段开平行四边形 $\{x_0 + x U_1 + y U_2 \mid 0 < x < 1,\ 0 < y < m\}$ 及其沿 $U_1$ 的 $0, 1, \ldots, m-1$ 步平移即无重铺满该开菱形的一般点. 若 $\operatorname{Stab}_H(F) = \{I, h_0\}$, 反射 $h_0$ 固定 $z$, 故保持自由方向集 $\{U_1, U_2\}$ 及强迫终点集 $\{U \mid z \cdot U > 1\}$ 不变. 由此得 $h_0(x_0) = x_0$. 两个不平行的单位向量不可能同时被同一反射固定, 故 $h_0(U_1) = U_2$ 且 $h_0(U_2) = U_1$. 因为 $V$ 在 $H$ 下不变且 $\{U_1, U_2\}$ 至少含一个 $V$ 中向量, 必有 $U_1 \in V$ 且 $U_2 \in V$. 对菱形内任一点 $x_0 + x U_1 + y U_2$ ($0 < x, y < N$), 有 $h_0(x_0 + x U_1 + y U_2) = x_0 + y U_1 + x U_2$. 记实数 $\xi$ 的最大整数部分为 $\lfloor \xi \rfloor$, 小数部分为 $\{\xi\} = \xi - \lfloor \xi \rfloor \in [0, 1)$. 进一步从一般点中去掉有限条坐标网格线 $x \in \mathbb{Z}$, $y \in \mathbb{Z}$ 以及有限条小数相等线 $\{x\} = \{y\}$. 对满足 $x, y \in (0, N) \setminus \mathbb{Z}$ 且 $\{x\} \neq \{y\}$ 的任一点, 它与镜像点 $(y, x)$ 的小数对 $(\{x\}, \{y\})$ 与 $(\{y\}, \{x\})$ 恰有一个满足第一分量严格小于第二分量. 故开集

$$
F_<^\circ = \big\{ x_0 + x U_1 + y U_2 \ \big|\ x, y \in (0, N) \setminus \mathbb{Z},\ \{x\} < \{y\} \big\}
$$

是有限个开三角形之并, 恰从 $F$ 内每个一般 $\{I, h_0\}$ 轨道中选出唯一代表. 同时平移 $x \mapsto x + 1$ 完全不改变小数部分 $\{x\}$ 与 $\{y\}$, 故当 $m \mid N$ 时, 取首点集为

$$
P_{U_1}(F) = \bigcup_{k = 0}^{N/m - 1} \big\{ x_0 + (km + \sigma) U_1 + y U_2 \ \big|\ \sigma \in (0, 1),\ y \in (0, N) \setminus \mathbb{Z},\ \sigma < \{y\} \big\},
$$

则各 $m$ 点直条 $p + j U_1$ ($p \in P_{U_1}(F)$, $0 \leqslant j < m$) 两两不交且无重铺满 $F_<^\circ$. 至此 $t = 1$ 的直条划分已全部完成.

以下设 $t \geqslant 2$ 且 $3 \nmid t$. 取待定的全局正整数尺度 $N \in 2m^2 \mathbb{N}$, 特别地 $m \mid N$. 对每个参数 $d \in \{3, 6, \ldots, 3(t - 1)\}$, 定义提升高度

$$
H_d = \frac{\cos\big((d / 2 + 1)\theta\big)}{\cos(d\theta / 2)} = \cos\theta - \tan(d\theta / 2)\sin\theta.
$$

当 $d$ 遍历 $3, 6, \ldots, 3(t - 1)$ 时, 角度 $d\theta / 2$ 落在 $[\pi / (2t),\ (t - 1)\pi / (2t)] \subset (0, \pi / 2)$ 内, 且 $(d / 2 + 1)\theta \leqslant (3t - 1)\pi / (6t) < \pi / 2$. 因此 $\cos(d\theta / 2) > 0$, $\cos((d / 2 + 1)\theta) > 0$, 从而全部 $H_d > 0$. 又因 $\sin\theta > 0$ 且 $\tan(d\theta / 2)$ 随 $d$ 严格递增, $H_d$ 随 $d \in \{3, 6, \ldots, 3(t - 1)\}$ 严格递减.

现在在 $\mathbb{R}^3$ 中放置如下两族三维线段. 对全部 $2t$ 个缺步方向 $u = r^j$ ($0 \leqslant j < 6t$, $3 \mid j$), 每个方向各放一条线段

$$
I_u = \big[0,\ (t - 1)N(u, 1)\big].
$$

对全部 $4t$ 个可用方向 $X = r^j \in V$ ($0 \leqslant j < 6t$, $3 \nmid j$), 每个方向各放 $t - 1$ 条不同斜率的线段

$$
I_{X, d} = \big[0,\ N(X, H_d)\big],\qquad d \in \big\{3, 6, \ldots, 3(t - 1)\big\}.
$$

记所有这 $2t + 4t(t - 1)$ 条三维线段的 Minkowski 和为紧凸多面体 $\mathcal{M} \subset \mathbb{R}^3$. 在水平面 $\mathbb{R}^2$ 上, 每个缺步方向 $u$ 的线段水平投影长为 $(t - 1)N$, 每个可用方向 $X$ 的 $t - 1$ 条线段水平投影长度之和也是 $(t - 1)N$. 故全部 $6t$ 个有向单位方向各自的水平投影总长均为 $(t - 1)N$, 每对相反方向合成长 $2(t - 1)N$ 的对边, $\mathcal{M}$ 的水平正投影是一个中心在原点且边长为 $2(t - 1)N$ 的闭正 $6t$ 边形 $\mathcal{Q}_N$.

取 $\mathcal{M}$ 的上表面, 其各个二维上面的水平正投影为有限个闭凸多边形 $F_1, \ldots, F_{M_1}$, 它们内部两两不交且并集等于 $\mathcal{Q}_N$. 设某块面 $F$ 对应的三维上面具有朝上外法向量 $(-z, 1)$. 生成线段 $[0, L_\gamma(U_\gamma, H_\gamma)]$ 在该面上自由当且仅当 $z \cdot U_\gamma = H_\gamma$, 而在 $z \cdot U_\gamma > H_\gamma$ 时强制取终点 $L_\gamma(U_\gamma, H_\gamma)$, 在 $z \cdot U_\gamma < H_\gamma$ 时强制取起点 $0$. 由于同一可用方向 $X$ 的 $t - 1$ 个高度 $H_d$ 两两不同, 同一有向方向在 $F$ 上至多有一条自由线段. 又因所有高度 $H_\gamma > 0$, 相反方向 $U$ 与 $-U$ 不可能同时满足 $z \cdot U > 0$ 与 $z \cdot (-U) > 0$, 故相反方向绝不同时自由. 二维面至少含两个不平行自由方向, 这唯一确定了 $z \in \mathbb{R}^2$, 且必有 $z \neq 0$. 群 $H$ 通过 $(x, x_3) \mapsto (hx, x_3)$ 保持上述两族三维生成线段整体不变, 因而置换面族 $\{F_1, \ldots, F_{M_1}\}$. 与 $t = 1$ 完全同理, 任何块 $F$ 的稳定子 $\operatorname{Stab}_H(F)$ 至多含一个非平凡元, 即以 $\mathbb{R} z$ 为镜轴的某个平面反射, 且该反射固定 $F$ 的自由线段共同基点

$$
x_0(F) = \sum_{z \cdot U_\gamma > H_\gamma} L_\gamma U_\gamma.
$$

我们只需在 $\{F_1, \ldots, F_{M_1}\}$ 的每个 $H$ 轨道中任取一块代表面 $F$, 并在 $F$ 的一般点中选出 $\operatorname{Stab}_H(F)$ 轨道代表划分为 $m$ 点直条. 按代表面 $F$ 所含自由缺步方向的数目分两种情形讨论. 因为自由缺步方向 $u$ 满足 $|u| = 1$ 且 $z \cdot u = 1$, 直线 $\{w \in \mathbb{R}^2 \mid z \cdot w = 1\}$ 与单位圆至多交于两点, 故 $F$ 内自由的缺步方向至多有两根.

**情形一.** 代表面 $F$ 内至多有一根自由的缺步方向. 设 $F$ 的全部自由平面线段为 $[0, L_1 U_1], \ldots, [0, L_q U_q]$, 其中 $q \geqslant 2$, 单位向量 $U_1, \ldots, U_q$ 两两不平行且无反向对, 至多一个属于缺步方向, 长度 $L_k \in \{N, (t - 1)N\}$. 我们在基点 $x_0(F)$ 之上对这 $q$ 条平面线段作一次局部单位高度提升, 即在 $\mathbb{R}^3$ 中取线段 $[0, L_k(U_k, 1)]$ ($1 \leqslant k \leqslant q$) 作 Minkowski 和并取其局部上表面投影. 因为这次局部提升对所有单位方向 $U_k$ 的单位长度高度一律取为 $1$, 任何局部二维上面对应的局部法向水平分量 $z'$ 都满足 $z' \cdot U_k = 1$, 该直线与单位圆恰交于两点. 所以局部上表面将 $F$ 细分为有限块内部两两不交的闭平行四边形

$$
P_{\mathrm{par}} = x_1 + [0, L_{k_1} U_{k_1}] + [0, L_{k_2} U_{k_2}].
$$

若 $\operatorname{Stab}_H(F) = \{I, h_0\}$ 非平凡, 因同一方向在 $F$ 中至多一条自由段, $h_0$ 保长度地置换集合 $\{[0, L_k U_k]\}_{k=1}^q$ 并固定 $x_0(F)$, 故 $h_0$ 也置换这些局部平行四边形面. 在局部平行四边形面的每个 $\operatorname{Stab}_H(F)$ 轨道中取一块代表 $P_{\mathrm{par}}$. 因 $U_1, \ldots, U_q$ 中至多一根缺步方向, $U_{k_1}$ 与 $U_{k_2}$ 中至少有一根属于 $V$. 若 $P_{\mathrm{par}}$ 在 $\operatorname{Stab}_H(F)$ 下的稳定子平凡, 取其中属于 $V$ 的一根方向, 不妨设为 $U_{k_1} \in V$, 其边长必为 $L_{k_1} = N$. 因 $m \mid N$, 将开平行四边形沿 $U_{k_1}$ 方向按长度 $m$ 等分即划分为沿 $U_{k_1}$ 的 $m$ 点直条. 若 $P_{\mathrm{par}}$ 被反射 $h_0$ 稳定, 则 $h_0$ 固定局部法向量 $z' \neq 0$ 与局部基点 $x_1$, 交换不平行的单位向量 $U_{k_1}$ 与 $U_{k_2}$. 由 $V$ 的 $H$ 不变性知 $U_{k_1}, U_{k_2}$ 均属于 $V$, 且两边长均为 $L_{k_1} = L_{k_2} = N$. 在真实单位步坐标 $x_1 + x U_{k_1} + y U_{k_2}$ ($0 < x, y < N$) 下, 与前文 $t = 1$ 的反射稳定菱形完全相同, 取开三角形并集 $\{\{x\} < \{y\}\}$ 并按 $m \mid N$ 沿 $U_{k_1}$ 每长 $m$ 分段, 即得 $P_{\mathrm{par}}$ 内每个一般 $\{I, h_0\}$ 轨道的代表直条划分.

**情形二.** 代表面 $F$ 内恰有两根自由的缺步方向 $u$ 与 $v$. 因为相反方向不能同时自由, $u$ 与 $v$ 的夹角严格位于 $(0, \pi)$ 内. 按逆时针小于 $\pi$ 的有向旋转角可将它们唯一写为

$$
u = r^{3a},\qquad v = r^d u,
$$

其中 $a \in \{0, 1, \ldots, 2t - 1\}$ 且 $d \in \{3, 6, \ldots, 3(t - 1)\}$. 由 $|u| = |v| = 1$ 及 $z \cdot u = z \cdot v = 1$, 向量 $z$ 必位于 $u$ 与 $v$ 的角平分线正方向上, 且模长为 $1 / \cos(d\theta / 2)$, 即

$$
z = \frac{r^{d/2} u}{\cos(d\theta / 2)}.
$$

考察紧邻 $u, v$ 外侧的两个有向单位向量

$$
X = r^{-1} u,\qquad Y = r v = r^{d+1} u.
$$

因为 $u, v$ 的指数被 $3$ 整除, $X$ 与 $Y$ 的指数模 $3$ 分别余 $-1$ 与 $+1$, 故 $X, Y \in V$. 两者之间的有向夹角为 $(d + 2)\theta \leqslant (3t - 1)\theta < \pi$, 故 $X$ 与 $Y$ 不平行. 直接计算内积得

$$
z \cdot X = \frac{\cos\big((d / 2 + 1)\theta\big)}{\cos(d\theta / 2)} = H_d,\qquad z \cdot Y = \frac{\cos\big((d / 2 + 1)\theta\big)}{\cos(d\theta / 2)} = H_d.
$$

这表明高度为 $H_d$ 的两条可用方向三维线段 $I_{X, d} = [0, N(X, H_d)]$ 与 $I_{Y, d} = [0, N(Y, H_d)]$ 必定同时在面 $F$ 上自由. 同时, 关于直线 $\mathbb{R} z$ 的平面反射在复平面上表示为

$$
\mathcal{S}(w) = \mathrm{e}^{2\mathrm{i}(3a + d/2)\theta} \bar{w} = r^{6a + d} S(w).
$$

由于 $3 \mid d$, 整数 $6a + d$ 是 $3$ 的倍数, 故 $r^{6a + d} \in \langle r^3 \rangle \subset H$, 从而 $\mathcal{S} \in H$. 因 $\mathcal{S}(z) = z$, 必有 $\operatorname{Stab}_H(F) = \{I, \mathcal{S}\}$, 且 $\mathcal{S}$ 固定基点 $x_0(F)$, 同时满足 $\mathcal{S}(u) = v$ 与 $\mathcal{S}(X) = Y$.

我们进一步用分圆域扩张次数证明面 $F$ 上除 $I_u, I_v, I_{X, d}, I_{Y, d}$ 这四条线段之外不存在任何其它自由线段. 记分圆子域 $K = \mathbb{Q}(r^3)$. 因为 $r$ 是本原 $6t$ 次单位根, $r^3$ 是本原 $2t$ 次单位根, 有理数域上的扩张次数分别为 $\dim_{\mathbb{Q}} \mathbb{Q}(r) = \varphi(6t)$ 与 $\dim_{\mathbb{Q}} K = \varphi(2t)$. 由 $3 \nmid t$ 知 $\gcd(3, 2t) = 1$, 故 $\varphi(6t) = \varphi(3)\varphi(2t) = 2\varphi(2t)$, 从而 $\mathbb{Q}(r)$ 作为 $K$ 线性空间的维数 $\dim_K \mathbb{Q}(r) = 2$. 若 $r^2 \in K$, 则 $r = r^3 \cdot (r^2)^{-1} \in K$, 与 $\dim_K \mathbb{Q}(r) = 2$ 矛盾. 故 $r^2 \notin K$, 这意味着 $r$ 与 $r^{-1}$ 在域 $K$ 上线性无关, $\mathbb{Q}(r)$ 分解为 $K$ 线性空间的直和

$$
\mathbb{Q}(r) = K r \oplus K r^{-1}.
$$

现在假设面 $F$ 上另有某条可用方向线段 $I_{U, e} = [0, N(U, H_e)]$ 自由, 其中 $U = r^j u \in V$ ($3 \nmid j$) 且 $e \in \{3, 6, \ldots, 3(t - 1)\}$. 条件 $z \cdot U = H_e$ 写为三角函数即是

$$
\frac{\cos\big((j - d / 2)\theta\big)}{\cos(d\theta / 2)} = \frac{\cos\big((e / 2 + 1)\theta\big)}{\cos(e\theta / 2)}.
$$

代入 $\cos(\eta\theta) = (r^\eta + r^{-\eta}) / 2$, 左边分子分母同乘 $r^{d/2}$, 右边分子分母同乘 $r^{e/2}$, 交叉相乘整理为

$$
(r^j + r^{d - j})(1 + r^e) = (r^{-1} + r^{e + 1})(1 + r^d).
$$

因为 $3 \mid d$ 且 $3 \mid e$, 元素 $1 + r^d$ 与 $1 + r^e$ 均属于 $K$. 在等式右边, $r^{-1}(1 + r^d) \in K r^{-1}$, 而 $r^{e+1}(1 + r^d) = r^e(1 + r^d) r \in K r$. 在等式左边, 因 $3 \nmid j$ 且 $3 \mid d$, 整数 $j$ 与 $d - j$ 模 $3$ 互为相反数且均不为 $0$, 故其中一个模 $3$ 余 $-1$, 另一个模 $3$ 余 $+1$. 记 $j, d - j$ 中模 $3$ 余 $-1$ 的整数为 $j'$, 另一个为 $j'' = d - j' \equiv 1 \pmod 3$. 于是 $r^{j'}(1 + r^e) \in K r^{-1}$ 且 $r^{j''}(1 + r^e) \in K r$. 由直和分解 $\mathbb{Q}(r) = K r \oplus K r^{-1}$ 的唯一性, 两边在 $K r^{-1}$ 分量上必须相等, 即

$$
r^{j'}(1 + r^e) = r^{-1}(1 + r^d).
$$

两边取复数模长, 因 $|r| = 1$ 且 $d\theta / 2, e\theta / 2 \in (0, \pi / 2)$, 可得 $2\cos(e\theta / 2) = 2\cos(d\theta / 2)$, 由余弦函数在 $(0, \pi / 2)$ 上的严格单调性推出 $e = d$. 再约去非零数 $1 + r^d$, 得 $r^{j'} = r^{-1}$, 故 $j' \equiv -1 \pmod{6t}$. 于是 $j \equiv -1 \pmod{6t}$ 或 $j \equiv d + 1 \pmod{6t}$, 即 $U = X$ 或 $U = Y$ 且 $e = d$. 这证明了情形二的每块代表面 $F$ 本身恰好就是由 $X, Y, u, v$ 四条线段生成的对称八边形

$$
F = x_0(F) + [0, N X] + [0, N Y] + \big[0, (t - 1)N u\big] + \big[0, (t - 1)N v\big].
$$

## 3. 对称八边形的斜坐标参数与有理无关性

固定情形二的一块代表面 $F$, 对应某个参数 $d \in \{3, 6, \ldots, 3(t - 1)\}$ ($t \geqslant 2$). 因为反射 $\mathcal{S} \in H$ 固定基点 $x_0(F)$, 将平面原点平移至 $x_0(F)$ 后, $\mathcal{S}$ 在新原点下仍为线性反射且平移不改变直条结构. 记平移去基点后的八边形为

$$
\mathcal{P}_N = [0, N X] + [0, N Y] + \big[0, (t - 1)N u\big] + \big[0, (t - 1)N v\big].
$$

我们以真实单位向量 $X, Y \in V$ 为斜坐标基向量, 将平面点 $x X + y Y$ 记作斜坐标 $(x, y) \in \mathbb{R}^2$. 此处 $(x, y)$ 仅作为表示真实平面点 $x X + y Y$ 的仿射坐标, 下文一切直条步长均保持原平面中 $V$ 的真实单位向量, 绝不将斜坐标映射当作等距变换.

在斜坐标 $(x, y)$ 下, $X = (1, 0)$, $Y = (0, 1)$, 反射 $\mathcal{S}$ 交换 $X$ 与 $Y$, 故表示为 $\mathcal{S}(x, y) = (y, x)$, 固定镜轴为对角线 $y = x$. 将 $u, v$ 按基 $X, Y$ 展开. 因 $X = r^{-1} u$, $v = r^d u$, $Y = r^{d+1} u$, 利用二维外积比较有向正弦面积得 $u = \alpha X + \beta Y$ 与 $v = \beta X + \alpha Y$, 其中

$$
\alpha = \frac{\sin\big((d + 1)\theta\big)}{\sin\big((d + 2)\theta\big)},\qquad \beta = \frac{\sin\theta}{\sin\big((d + 2)\theta\big)}.
$$

由于 $t \geqslant 2$ 且 $3 \leqslant d \leqslant 3(t - 1)$, 角度满足 $0 < \theta < (d + 1)\theta \leqslant (3t - 2)\theta = \pi - 2\theta < \pi - \theta$ 以及 $0 < (d + 2)\theta \leqslant \pi - \theta < \pi$. 因此 $\sin((d + 2)\theta) > 0$ 且 $\sin((d + 1)\theta) > \sin\theta > 0$, 即严格有 $\alpha > \beta > 0$. 在斜坐标下八边形写为 $\mathcal{P}_N = N P$, 其中基础八边形为

$$
P = [0, 1]^2 + [0, t - 1](\alpha, \beta) + [0, t - 1](\beta, \alpha).
$$

基础八边形 $P$ 包含在正方形 $[0, d_P]^2$ 中, 这里轴端坐标 $d_P = 1 + (t - 1)(\alpha + \beta) > 0$. 八边形 $P$ 关于中心 $(d_P / 2, d_P / 2)$ 中心对称且关于对角反射 $(x, y) \mapsto (y, x)$ 对称, 在左下轴端 $(0, 0)$ 处接有长 $1$ 的左竖直边与长 $1$ 的下水平边, 在右上轴端 $(d_P, d_P)$ 处接有长 $1$ 的上水平边与长 $1$ 的右竖直边, 其余四条边斜率分别为 $\alpha / \beta$ 与 $\beta / \alpha$.

下面验证八边形 $P$ 与可用步集 $V$ 具备后续镜轴条带定理所需的全部三项代数输入.

**第一项输入是斜率无理性 $\alpha / \beta \notin \mathbb{Q}$.** 假设 $q = \alpha / \beta = \sin((d + 1)\theta) / \sin\theta \in \mathbb{Q}$. 用 $r = \mathrm{e}^{\mathrm{i}\theta}$ 展开正弦比值得

$$
q = \frac{r^{d + 1} - r^{-d - 1}}{r - r^{-1}},
$$

去分母并同乘 $r$ 后移项整理为

$$
(r^d - q) r^2 = r^{-d} - q.
$$

因为 $d\theta \in [\pi / t,\ (t - 1)\pi / t] \subset (0, \pi)$, 复数 $r^d$ 的虚部 $\sin(d\theta) > 0$, 故 $r^d \notin \mathbb{R}$. 而 $q \in \mathbb{Q} \subset \mathbb{R}$, 所以 $r^d - q \neq 0$. 又因 $3 \mid d$, 有 $r^d, r^{-d} \in K = \mathbb{Q}(r^3)$ 且 $q \in K$, 从而 $r^2 = (r^{-d} - q) / (r^d - q) \in K$, 这与第 2 节已证的 $r^2 \notin K$ 矛盾. 因此 $\alpha / \beta$ 与其倒数 $\beta / \alpha$ 均为无理数.

**第二项输入是所有额外可用步与 $X, Y$ 的有理线性无关性.** 因为 $u = r^{3a} \in K$ 且 $v = r^{3a+d} \in K$, 我们有 $X = r^{-1} u \in K r^{-1}$ 以及 $Y = r v \in K r$. 任取一个可用步 $U = r^j \in V$ ($3 \nmid j$). 由于 $j \equiv -1 \pmod 3$ 或 $j \equiv 1 \pmod 3$, 向量 $U$ 必属于子空间 $K r^{-1}$ 或子空间 $K r$ 之一. 假设 $U$ 落在 $X, Y$ 的有理张成中, 即存在 $a_1, a_2 \in \mathbb{Q} \subset K$ 使得 $U = a_1 X + a_2 Y$. 在直和分解 $\mathbb{Q}(r) = K r^{-1} \oplus K r$ 中, $a_1 X \in K r^{-1}$ 而 $a_2 Y \in K r$, 但 $U$ 纯属于其中一个直和分量, 故必有 $a_1 = 0$ 或 $a_2 = 0$. 再由 $|U| = |X| = |Y| = 1$ 及 $a_1, a_2 \in \mathbb{R}$, 只能有 $(a_1, a_2) = (\pm 1, 0)$ 或 $(0, \pm 1)$, 即 $U \in \{\pm X, \pm Y\}$. 这证明了无需筛除任何步, 对每个额外步 $U \in V \setminus \{\pm X, \pm Y\}$, 三个向量 $X, Y, U$ 在 $\mathbb{Q}$ 上线性无关. 同时因 $t \geqslant 2$, 集合 $V \setminus \{\pm X, \pm Y\}$ 含有 $4t - 4 \geqslant 4$ 个有向向量, 必非空.

**第三项输入是基础八边形 $P$ 的各边向量均属于整格 $\Lambda$.** 在原平面中, 基础八边形 $P$ 的各条边向量依次为 $\pm X$, $\pm Y$, $\pm (t - 1)u$ 与 $\pm (t - 1)v$. 第 1 节已由 $3 \nmid t$ 证得 $\Lambda = \sum_{U \in V} \mathbb{Z} U = \mathbb{Z}[r]$, 而 $X, Y, u, v$ 均为 $r$ 的整次幂且 $t - 1 \in \mathbb{Z}$, 故 $P$ 的所有边向量直接属于 $\Lambda$, 无需额外乘清分母整数. 从原点 $(0, 0) \in \Lambda$ 出发沿 $P$ 的边界逐边相加, 知 $P$ 的全部顶点包括右上轴端 $(d_P, d_P)$ 也都属于 $\Lambda$.

在此可以考察一个具体小参数算例 $(n, k) = (12, 28)$, 对应 $t = 2$, $m = 7$, 即正十二边形的 $28$ 等分. 此时 $r = \mathrm{e}^{\pi\mathrm{i}/6}$, $|H| = 8$, $|C| = 4$, 唯一的参数为 $d = 3$. 取 $u = 1$, $v = r^3 = \mathrm{i}$, 则 $X = r^{-1}$, $Y = r^4$, 提升高度 $H_3 = (\sqrt{3} - 1) / 2$. 在 $X, Y$ 斜坐标下 $(\alpha, \beta) = (\sqrt{3}, 1)$, 基础八边形轴端坐标 $d_P = 2 + \sqrt{3}$ 为无理数, 额外步 $r$ 在斜坐标下为 $(2, \sqrt{3})$, 与 $(1, 0), (0, 1)$ 有理无关, 且由 $r - 2X = (0, \sqrt{3})$ 及 $\mathcal{S}(r) - 2Y = (\sqrt{3}, 0)$ 立见斜边向量 $(\sqrt{3}, 1)$ 与 $(1, \sqrt{3})$ 均落在 $\Lambda$ 内. 放大任意正整数倍 $N$ 后轴端坐标 $N(2 + \sqrt{3})$ 仍为无理数, 不能被条长 $7$ 整除, 这直观体现了下文处理任意实数轴长余量的必要性. 同时这也揭示了条件 $3 \nmid t$ 在本构造中的精确代数边界. 若 $3 \mid t$, 例如 $t = 3$ 时 $r = \mathrm{e}^{\pi\mathrm{i}/9}$ 为本原 $18$ 次单位根, $\dim_K \mathbb{Q}(r) = \varphi(18) / \varphi(6) = 3$. 此时全部可用步 $V$ 均落在二维 $K$ 子空间 $K r + K r^{-1}$ 内, 该子空间不含缺步方向 $u = 1$, 否则同乘 $r$ 将迫使 $r$ 在 $K$ 上满足次数至多为 $2$ 的代数方程, 故缺步边向量无法落入可用步的有理张成中.

因为 $d \in \{3, 6, \ldots, 3(t - 1)\}$ 至多有 $t - 1$ 种取值, 代表面的形状仅有有限种. 一旦我们对固定一种对称八边形 $P$ 证明当 $N \in 2m^2 \mathbb{N}$ 充分大时可实现一般镜像对的 $m$ 点直条划分, 只需取这有限种八边形各自所需的下界之最大值作为统一的 $N \in 2m^2 \mathbb{N}$, 即可同时完成全部代表面的构造.

## 4. 模 $m$ 环面上的端点差分与无理斜率振幅估计

从本节起至第 8 节, 我们在斜坐标平面上完整证明带固定对角镜轴的凸多边形直条代表定理. 为使表述自足且记号简洁, 在第 4 节至第 8 节中固定如下局部记号. 设整数 $m \geqslant 2$. 设有限步集 $V = -V$ 包含两个指定的不平行等长步 $A$ 与 $B$, 平面反射 $S$ 交换 $A$ 与 $B$. 以 $A, B$ 为斜坐标单位基, 点 $x A + y B$ 记为 $(x, y) \in \mathbb{R}^2$, 从而 $A = (1, 0)$, $B = (0, 1)$, $S(x, y) = (y, x)$. 在前文八边形应用中即为 $A = X$, $B = Y$, $S = \mathcal{S}$. 从其余反向对 $\{U, -U\} \subset V \setminus \{\pm A, \pm B\}$ 中各固定选出一个代表方向组成集合 $V_*$, 记 $s = |V_*| \geqslant 1$. 每个 $U \in V_*$ 都满足 $A, B, U$ 在 $\mathbb{Q}$ 上线性无关. 整格仍记为 $\Lambda = \mathbb{Z} A + \mathbb{Z} B + \sum_{U \in V_*} \mathbb{Z} U$.

在本节至第 8 节中, 不再使用前文的指数差字母, 改以实数 $d > 0$ 表示基础凸多边形 $P$ 的右上轴端坐标, 在前文八边形应用中即为 $d = d_P = 1 + (t - 1)(\alpha + \beta)$. 设 $P \subset [0, d]^2$ 是紧凸多边形, 关于反射 $S$ 与中心 $(d / 2, d / 2)$ 对称, $P$ 的各条边向量均属于 $\Lambda$, 在左下轴端 $(0, 0)$ 处接有长 $c_{\mathrm{left}} > 0$ 的左竖直边 $\{0\} \times [0, c_{\mathrm{left}}]$ 与下水平边 $[0, c_{\mathrm{left}}] \times \{0\}$, 在右上轴端 $(d, d)$ 处接有长 $c_{\mathrm{right}} > 0$ 的上水平边 $[d - c_{\mathrm{right}}, d] \times \{d\}$ 与右竖直边 $\{d\} \times [d - c_{\mathrm{right}}, d]$, 而其余各条边的斜率全部属于某个固定的有限无理数集 $\Sigma \subset \mathbb{R} \setminus \mathbb{Q}$. 我们要证明当放大倍数 $N \in 2m^2 \mathbb{N}$ 充分大时, 可通过有限次仿射比较从 $NP$ 的每个一般 $S$ 镜像对中恰选一个代表点, 并将所选代表点无重地划分为步向属于 $V$ 的 $m$ 点直条.

定义模 $m$ 二维周期环面

$$
Z = \mathbb{R}^2 / (m\mathbb{Z} A + m\mathbb{Z} B).
$$

在本节至第 7 节的记账计算中, 平面上的多边形示性函数 $1_L$ 均在避开有限条边界直线的一般点上取值. 对紧支集有限多边形函数 $\varphi$, 定义向环面 $Z$ 的计重投影 $\pi\varphi$ 为在每个陪集 $z + m\mathbb{Z} A + m\mathbb{Z} B$ 上的有限求和

$$
(\pi\varphi)(z) = \sum_{w \in z + m\mathbb{Z} A + m\mathbb{Z} B} \varphi(w),\qquad z \in Z.
$$

对任意向量 $U$, 定义推点平移算子 $T_U$ 为 $(T_U f)(p) = f(p - U)$, 故 $T_U 1_L = 1_{L + U}$, 且在 $Z$ 上有 $\pi T_U = T_U \pi$ 以及 $T_{mA} = T_{mB} = 1$. 记竖直差分算子 $\partial = T_B - 1$, 以及沿步 $U$ 的 $m$ 项平移和算子

$$
P_U = \sum_{j = 0}^{m - 1} T_{jU}.
$$

在环面 $Z$ 上显然有 $P_B \partial = \partial P_B = T_{mB} - 1 = 0$.

在斜坐标平面上, 固定横坐标 $x$ 与纵坐标小数部分 $\{y\}$ 的等距点列 $\{(x, \{y\} + k) \mid k \in \mathbb{Z}\}$ 称为一列. 固定一对小数部分 $(\{x\}, \{y\}) \in [0, 1)^2$ 的全体列, 即彼此相差 $A$ 的整数倍的所有列, 称为一轨. 在同一轨内, 各列按横坐标整数部分模 $m$ 的余数 $\lfloor x \rfloor \bmod m \in \{0, 1, \ldots, m - 1\}$ 进一步区分为 $m$ 个横余类. 若某一列在待铺区域中的点集是一段连续竖直点集 $I_{\mathrm{col}} = \{(x, y_0 + k) \mid 0 \leqslant k < K_0\}$ ($K_0 \in \mathbb{Z}_{\geqslant 0}$), 我们按纵坐标增大即沿 $+B$ 方向从下向上铺条. 称下端第一个待铺点 $(x, y_0)$ 在 $Z$ 上的投影点为该列的下端标记, 其纵坐标整数部分模 $m$ 即 $\lfloor y_0 \rfloor \bmod m$ 称为该列的高度余数, 并称上端外第一个点 $(x, y_0 + K_0)$ 在 $Z$ 上的投影点为该列的上端标记. 直接逐点计算 $\partial 1_{I_{\mathrm{col}}}(p) = 1_{I_{\mathrm{col}}}(p - B) - 1_{I_{\mathrm{col}}}(p)$ 可见, 段内相邻点两两相消, 仅在 $p = (x, y_0 + K_0)$ 处取 $+1$, 在 $p = (x, y_0)$ 处取 $-1$, 当 $K_0 = 0$ 时空段两端重合亦恰相消为零. 因此, 对每列截段连续的区域 $L$, 定义其环面端点差分为

$$
D(L) = \pi \partial 1_L,
$$

则 $D(L)$ 在 $Z$ 的每个点上的取值恰好等于 $L$ 中全部列的上端标记总重数减去下端标记总重数.

对于定义在 $Z$ 上的整值有限多边形函数组 $F = ((g_U)_{U \in V_*}, h)$, 定义差分算子

$$
\mathcal{L} F = \sum_{U \in V_*} (T_{mU} - 1) \partial g_U + P_A \partial h,
$$

并记范数 $\|F\|_\infty = \max(\max_{U \in V_*} \|g_U\|_\infty, \|h\|_\infty)$. 对随 $N$ 变化的 $Z$ 上整值有限多边形函数 $f_1, f_2$, 写 $f_1 \equiv f_2$ 表示存在整值有限多边形函数组 $F$ 使得 $f_1 - f_2 = \mathcal{L} F$ 且当 $N \to \infty$ 时 $\|F\|_\infty = o(N^2)$. 同时, 对 $Z$ 上的有界函数 $f$, 定义其横向振幅为

$$
\operatorname{osc}_A f = \sup_{z \in Z,\ 0 \leqslant j < m} \big| f(z + jA) - f(z) \big|.
$$

**引理 1.** 设固定有限无理数集 $\Sigma \subset \mathbb{R} \setminus \mathbb{Q}$. 设带符号有限多边形链 $L$ 由有界多块多边形加减而成, 每块直径为 $O(N)$, 边界由有界多条常规边与至多一条特殊阶梯边组成. 这里常规边是指竖直边, 水平边, 斜率属于 $\Sigma$ 的斜边或长度有固定常数上界 $O(1)$ 的短边, 而特殊阶梯边是指总列端数为 $O(N)$ 且由若干水平长度恰为 $m$ 的水平线段与若干竖直线段交替拼接而成的折线. 则有 $\|D(L)\|_\infty = O(N)$, 且

$$
\operatorname{osc}_A D(L) = o(N),
$$

其中无穷小量 $o(N)$ 对 $L$ 的任意平面平移以及对任一斜边截取任意连续横区间前缀均一致成立.

**证明.** 将有向边界逐段分解, 每条一般竖线上的端点差分 $\partial 1_L$ 是各条非竖直有向边贡献的代数和, 竖直边在一般竖线上无交点从而贡献恒为零. 长度为 $O(1)$ 的短边在固定小数对 $(\alpha, \beta) \in [0, 1)^2$ 下横跨的列数为 $O(1)$, 对 $\|D(L)\|_\infty$ 与 $\operatorname{osc}_A D(L)$ 的贡献均为 $O(1) = o(N)$.

考察位于高度 $y = \eta$ 且横区间为 $[x_1, x_2]$ ($x_2 - x_1 = O(N)$) 的一条水平边. 固定小数对 $(\alpha, \beta)$, 与该水平边相交的列为 $\alpha + i \in [x_1, x_2]$ ($i \in \mathbb{Z}$), 交点给出的列端纵坐标仅由 $\eta$ 与 $\beta$ 决定, 与整数 $i$ 完全无关. 当 $i$ 遍历满足 $\alpha + i \in [x_1, x_2]$ 的连续整数区间时, 各个横余类 $i \bmod m \in \{0, \ldots, m - 1\}$ 出现的次数两两相差至多 $1$. 故一条水平边对 $\|D(L)\|_\infty$ 贡献 $O(N)$, 对 $\operatorname{osc}_A D(L)$ 的贡献至多为 $1$. 若为特殊阶梯边, 其每一段水平线段的长度恰为 $m$, 在一般位置下恰包含同一轨中全部 $m$ 个横余类各 $1$ 列且高度标记相同, 故每段长 $m$ 水平线段对 $\operatorname{osc}_A$ 的贡献恒等于 $0$, 整条阶梯边对 $\operatorname{osc}_A D(L)$ 的贡献为零, 而由总列端数为 $O(N)$ 知其对 $\|D(L)\|_\infty$ 的贡献为 $O(N)$.

最后考察斜率为固定无理数 $\kappa \in \Sigma$ 的斜边 $y = \kappa x + \gamma$, 其中 $x$ 取在任意连续区间 $[x_1, x_2]$ ($0 \leqslant x_2 - x_1 \leqslant C_0 N$). 固定小数对 $(\alpha, \beta)$ 与一个横余类 $r_0 \in \{0, \ldots, m - 1\}$. 满足 $\alpha + i \in [x_1, x_2]$ 且 $i \equiv r_0 \pmod m$ 的整数写为 $i = r_0 + mk$, 这里 $k$ 遍历某个连续整数区间 $k_0 \leqslant k < k_0 + J$, 样本数 $J = (x_2 - x_1) / m + O(1) \leqslant C_0 N / m + 2$, 且同一区间 $[x_1, x_2]$ 下不同横余类 $r_0$ 的样本总数 $J$ 两两相差至多 $1$. 在第 $k$ 个样本列处, 斜边高度为 $y(k) = \kappa(\alpha + r_0) + \gamma + m\kappa k$. 纵小数固定为 $\beta$ 时, 该列端点的高度余数落在指定余类 $s_0 \in \{0, \ldots, m - 1\}$, 当且仅当实数 $(y(k) - \beta) / m = \theta_0 + \kappa k$ 在模 $1$ 圆周 $\mathbb{R} / \mathbb{Z}$ 上落在某个确定的长度为 $1 / m$ 的半开弧 $I_{s_0}$ 内, 其中初始相位 $\theta_0 = (\kappa(\alpha + r_0) + \gamma - \beta) / m$.

任给正整数 $Q_0 \geqslant 1$. 因 $\kappa \notin \mathbb{Q}$, 由连分数逼近存在既约分数 $p / q$ 满足 $q \geqslant Q_0$ 且 $|\kappa - p / q| < 1 / q^2$. 将连续 $J$ 个样本指标按每连续 $q$ 个分为 $\lfloor J / q \rfloor$ 个完整块, 末尾剩不足 $q$ 个指标. 在任一完整块 $\{k_1 + \nu \mid 0 \leqslant \nu < q\}$ 中, 记 $\varphi_0 = \theta_0 + \kappa k_1$, 则对每个 $0 \leqslant \nu < q$ 有

$$
\left| (\varphi_0 + \kappa \nu) - \left( \varphi_0 + \frac{p \nu}{q} \right) \right| = \nu \left| \kappa - \frac{p}{q} \right| < \frac{q}{q^2} = \frac{1}{q}.
$$

因 $\gcd(p, q) = 1$, 点集 $\{\varphi_0 + p\nu / q \bmod 1 \mid 0 \leqslant \nu < q\}$ 是圆周 $\mathbb{R} / \mathbb{Z}$ 上间隔恰为 $1 / q$ 的均匀 $q$ 等分点集, 落在长 $1 / m$ 的弧 $I_{s_0}$ 内的等分点个数与 $q / m$ 相差至多 $1$. 每个真实样本点与对应等分点距离严格小于 $1 / q$, 只有距弧 $I_{s_0}$ 两个端点小于 $1 / q$ 的等分点才可能因摄动进出 $I_{s_0}$, 而间隔 $1 / q$ 的等分点在每个端点两侧 $1 / q$ 邻域内至多有 $2$ 个, 两端合计至多 $4$ 个. 故每个完整块落在 $I_{s_0}$ 内的样本数与 $q / m$ 相差至多 $5$. 汇总全部完整块与末尾不足 $q$ 个余项, 该横余类命中高度余类 $s_0$ 的频数 $N(r_0, s_0)$ 满足

$$
\left| N(r_0, s_0) - \frac{J}{m} \right| \leqslant 5 \left\lfloor \frac{J}{q} \right\rfloor + q \leqslant \frac{5 C_0 N}{m q} + q + \frac{10}{q}.
$$

该上界完全不依赖相位 $\theta_0$, 平移位置及截断区间 $[x_1, x_2]$. 对任意两个横余类作差, 因两者的 $J$ 相差至多 $1$, 它们的频数差不超过 $10 C_0 N / (mq) + 2q + 21$. 先取固定分母 $q$ 使 $10 C_0 / (mq)$ 任意小, 再令 $N \to \infty$, 即证得一致估计 $\operatorname{osc}_A D(L) = o(N)$. 证毕.

**引理 2.** 设带符号多边形链 $L$ 满足引理 1 的条件. 若平移向量 $w \in m\Lambda$ 可表为至多 $O(N)$ 步 $\pm mU$ ($U \in V_* \cup \{A, B\}$) 之和, 则在 $Z$ 上有

$$
D(L + w) \equiv D(L).
$$

进一步, 若平行四边形 $\Pi_0 = p_0 + [0, w_1] + [0, w_2]$ 直径为 $O(N)$, 边方向为水平, 竖直或斜率属于 $\Sigma$, 且两条邻边向量 $w_1, w_2 \in m\Lambda$ 各有长度 $O(N)$ 的 $\pm mU$ 字表示, 则有

$$
m D(\Pi_0) \equiv 0.
$$

**证明.** 先证平移不变性. 在环面 $Z$ 上 $T_{mA} = T_{mB} = 1$, 故在 $w$ 的 $\pm mU$ 字表示中省去所有 $\pm mA$ 与 $\pm mB$ 步后不改变 $Z$ 上的平移算子 $T_w$. 设剩余字为 $w' = \sum_{\tau = 1}^{M_2} \varepsilon_\tau m U_\tau$, 其中 $M_2 = O(N)$, $\varepsilon_\tau \in \{+1, -1\}$, $U_\tau \in V_*$. 记部分和 $w_\tau = \sum_{\nu = 1}^\tau \varepsilon_\nu m U_\nu$ ($w_0 = 0$). 利用望远镜展开, 当 $\varepsilon_\tau = +1$ 时 $T_{w_\tau} - T_{w_{\tau-1}} = (T_{m U_\tau} - 1) T_{w_{\tau-1}}$, 当 $\varepsilon_\tau = -1$ 时 $T_{w_\tau} - T_{w_{\tau-1}} = -(T_{m U_\tau} - 1) T_{w_\tau}$. 合并同类方向得

$$
D(L + w) - D(L) = (T_{w'} - 1) D(L) = \sum_{U \in V_*} (T_{mU} - 1) f_U,
$$

其中每个 $f_U$ 是至多 $M_2 = O(N)$ 个形如 $\pm D(L + \tilde{w})$ 的整值多边形函数之和. 因为每项 $D(L + \tilde{w}) = \pi \partial 1_{L + \tilde{w}}$ 最左侧带有 $\partial = T_B - 1$, 它在 $Z$ 的每条 $B$ 循环 $\{(x, y_0 + k) \mid 0 \leqslant k < m\}$ ($x \in [0, m)$, $y_0 \in [0, 1)$) 上的 $m$ 项和恒等于 $0$, 故 $f_U$ 在每条 $B$ 循环上的和也恒等于 $0$. 同时由引理 1 对平移的一致性, $\operatorname{osc}_A f_U \leqslant M_2 \cdot o(N) = o(N^2)$.

下面不作任何除法, 纯用整数运算提取原函数. 在基本域 $(x, y) \in [0, m)^2$ 上令 $\tilde{f}_U(x, y) = f_U(x, y) - f_U(\{x\}, y)$. 因 $x - \{x\} = \lfloor x \rfloor \in \{0, 1, \ldots, m - 1\}$, 有 $\|\tilde{f}_U\|_\infty \leqslant \operatorname{osc}_A f_U = o(N^2)$, 且 $\tilde{f}_U$ 在每条 $B$ 循环上的和仍等于 $0 - 0 = 0$. 对 $x \in [0, m)$, $y_0 \in [0, 1)$ 及 $0 \leqslant k \leqslant m - 1$, 定义整值多边形函数

$$
g_U(x, y_0 + k) = -\sum_{\nu = 1}^k \tilde{f}_U(x, y_0 + \nu),
$$

其中 $k = 0$ 时空和取 $0$. 验证 $\partial g_U(z) = g_U(z - B) - g_U(z)$. 当 $1 \leqslant k \leqslant m - 1$ 时, $g_U(x, y_0 + k - 1) - g_U(x, y_0 + k) = \tilde{f}_U(x, y_0 + k)$. 当 $k = 0$ 时, 在模 $m$ 环面 $Z$ 上 $(x, y_0) - B = (x, y_0 + m - 1)$, 故 $g_U(x, y_0 + m - 1) - g_U(x, y_0) = -\sum_{\nu = 1}^{m - 1} \tilde{f}_U(x, y_0 + \nu) = \tilde{f}_U(x, y_0)$, 最后一步用到了循环总和为零. 因此在 $Z$ 上精确有 $\partial g_U = \tilde{f}_U$, 且 $\|g_U\|_\infty \leqslant (m - 1)\|\tilde{f}_U\|_\infty = o(N^2)$.

考察余下的整值函数

$$
\rho = \big( D(L + w) - D(L) \big) - \sum_{U \in V_*} (T_{mU} - 1) \partial g_U = \sum_{U \in V_*} (T_{mU} - 1) \big( f_U(\{x\}, y) \big).
$$

因为 $f_U(\{x\}, y)$ 仅依赖 $\{x\}$ 与 $y$ 从而对 $T_A$ 不变, 且 $T_{mU}$ 与 $T_A$ 交换, 函数 $\rho$ 对 $T_A$ 不变. 同时 $\rho$ 的表达式中每一项在每条 $B$ 循环上的和均为零. 再看幅度, 由 $\|D(L + w) - D(L)\|_\infty = O(N) = o(N^2)$ 及 $\|(T_{mU} - 1)\partial g_U\|_\infty \leqslant 4 \|g_U\|_\infty = o(N^2)$, 由三角不等式直接得 $\|\rho\|_\infty = o(N^2)$. 在基本域 $[0, m)^2$ 上定义整值函数 $h$, 当 $x \in [0, 1)$, $y_0 \in [0, 1)$, $0 \leqslant k \leqslant m - 1$ 时令

$$
h(x, y_0 + k) = -\sum_{\nu = 1}^k \rho(x, y_0 + \nu),
$$

而当 $x \in [1, m)$ 时令 $h(x, y) = 0$. 于是当 $x \in [0, 1)$ 时 $(\partial h)(x, y) = \rho(x, y)$, 当 $x \in [1, m)$ 时 $(\partial h)(x, y) = 0$. 对任意 $(x, y) \in [0, m)^2$, 在 $(P_A \partial h)(x, y) = \sum_{j = 0}^{m - 1} (\partial h)(x - j \bmod m,\ y)$ 的 $m$ 项求和中, 仅有 $j = \lfloor x \rfloor$ 那一项的横坐标落在 $[0, 1)$ 内, 取值为 $(\partial h)(\{x\}, y) = \rho(\{x\}, y) = \rho(x, y)$. 故 $P_A \partial h = \rho$ 且 $\|h\|_\infty \leqslant (m - 1)\|\rho\|_\infty = o(N^2)$, 这证明了 $D(L + w) \equiv D(L)$.

再证平行四边形 $\Pi_0 = p_0 + [0, w_1] + [0, w_2]$ 的 $m$ 倍消去律. 因 $P_B \partial = 0$, 在 $Z$ 上有 $\sum_{\ell = 0}^{m - 1} T_{\ell B} D(\Pi_0) = 0$, 从而

$$
m D(\Pi_0) = \sum_{\ell = 1}^{m - 1} (1 - T_{\ell B}) D(\Pi_0) = \sum_{\ell = 1}^{m - 1} \big( D(\Pi_0) - D(\Pi_0 + \ell B) \big).
$$

对每个固定的 $1 \leqslant \ell \leqslant m - 1$, 在每条一般竖线上比较区间示性函数 $[a_0, b_0]$ 与平移区间 $[a_0 + \ell, b_0 + \ell]$ 的差 $[a_0, a_0 + \ell] - [b_0, b_0 + \ell]$ 可见, 差函数 $1_{\Pi_0} - 1_{\Pi_0 + \ell B}$ 等于 $\Pi_0$ 的有向边界各边沿竖直线段 $[0, \ell B]$ 扫出的有符号窄平行四边形之和. 在平行四边形 $\Pi_0$ 中, 两对相对边各自方向相反且恰好平移相差另一条邻边向量 $w_2 \in m\Lambda$ 或 $w_1 \in m\Lambda$, 即在一般点上有

$$
1_{\Pi_0} - 1_{\Pi_0 + \ell B} = \varepsilon_1 (1_{E_1} - 1_{E_1 + w_2}) + \varepsilon_2 (1_{E_2} - 1_{E_2 + w_1}),
$$

其中 $\varepsilon_1, \varepsilon_2 \in \{0, +1, -1\}$, 窄平行四边形 $E_1, E_2$ 由 $\Pi_0$ 的一条边与竖直短边 $[0, \ell B]$ ($\ell < m = O(1)$) 张成, 满足引理 1 的条件. 对两对窄带应用刚证的平移不变性得 $D(E_1) - D(E_1 + w_2) \equiv 0$ 及 $D(E_2) - D(E_2 + w_1) \equiv 0$, 求和即得 $m D(\Pi_0) \equiv 0$. 证毕.

## 5. 上半多边形的缩小扣方分解与反射余项恒等式

现在对放大倍数 $N \in 2m^2 \mathbb{N}$ 考察多边形 $NP \subset [0, Nd]^2$ 在镜轴 $y = x$ 上方的上半块

$$
NP^+ = \big\{ (x, y) \in NP \ \big|\ y \geqslant x \big\}.
$$

令 $a = N / (2m) \in m\mathbb{N}$. 将 $NP$ 的对角线轴段 $\{(x, x) \mid 0 \leqslant x \leqslant Nd\}$ 等分为 $2m$ 段, 第 $\tau$ 段的坐标范围为 $[\tau ad,\ (\tau + 1)ad]$ ($0 \leqslant \tau < 2m$), 每段坐标长度均为 $ad$. 在第 $\tau$ 段上, 从右端点 $(\tau + 1)ad$ 向左端点 $\tau ad$ 紧挨着连续排列边长为 $m$ 的轴上斜坐标正方形

$$
Q_{\tau, \nu} = \big[ (\tau + 1)ad - (\nu + 1)m,\ (\tau + 1)ad - \nu m \big]^2,\qquad 0 \leqslant \nu < \lfloor ad / m \rfloor,
$$

每段左端剩余一段坐标长度严格小于 $m$ 的短轴段.

验证当 $N$ 充分大时这些正方形全部包含在 $NP$ 内部. 基础多边形 $P$ 的上边界 $y = u_{\mathrm{top}}(x)$ 在 $[0, d]$ 上是凹函数. 在左端 $x = 0$ 处有正长竖边使 $u_{\mathrm{top}}(0) - 0 = c_{\mathrm{left}} > 0$, 在上水平边左端 $x = d - c_{\mathrm{right}}$ 处有 $u_{\mathrm{top}}(d - c_{\mathrm{right}}) - (d - c_{\mathrm{right}}) = c_{\mathrm{right}} > 0$. 由凹性知在 $[0, d - c_{\mathrm{right}}]$ 上恒有 $u_{\mathrm{top}}(x) - x \geqslant \min(c_{\mathrm{left}}, c_{\mathrm{right}}) = c_* > 0$, 而在 $[d - c_{\mathrm{right}}, d]$ 上恒有 $u_{\mathrm{top}}(x) = d$. 当 $N$ 充分大使得 $a c_* > m$ 且 $a c_{\mathrm{right}} > m$ 时, 对任何满足 $0 \leqslant s \leqslant s + m \leqslant Nd$ 的轴上正方形 $[s, s + m]^2$, 其左上角点 $(s, s + m)$ 均严格位于上边界 $N u_{\mathrm{top}}(s / N)$ 下方或恰在 $s + m = Nd$ 处触及上水平边右端, 由凸性与 $S$ 对称性知整个 $[s, s + m]^2 \subset NP$, 且对缩小多边形 $aP$ 同样成立.

记 $R_0$ 为从 $NP^+$ 中扣去上述全部 $2m$ 段中的各个上半方形 $Q_{\tau, \nu} \cap \{y \geqslant x\}$ 后所得的余区. 记 $R_1$ 为在缩小多边形 $aP$ 的上半块 $aP^+$ 中按同一规则在单段轴 $[0, ad]$ 上从右端点 $ad$ 向左排满边长 $m$ 的正方形并扣去各个上半方形后所得的余区. 本节证明如下分解式.

**命题 1.** 当 $N \in 2m^2 \mathbb{N}$ 充分大时, 存在定义在 $Z$ 上的整值有限多边形函数组 $F$ 与整值有限多边形函数 $g$, 使得在 $Z$ 上成立

$$
D(R_0) = \mathcal{L} F + \partial (1 - S) g,\qquad \|F\|_\infty = o(N^2),\quad \|g\|_\infty = o(N).
$$

**证明.** 分两步完成. 第一步证明 $D(R_0) \equiv 2m D(R_1)$. 因为 $P$ 的各边向量属于 $\Lambda$, 从 $(0, 0) \in \Lambda$ 出发沿上边界逐边相加可知 $P^+$ 的全部顶点 $w_1, \ldots, w_r$ 均属于整格 $\Lambda$, 其中按逆时针边界顺序令 $w_1 = (0, 0)$, $w_2 = (d, d)$ 为对角线轴边. 我们先在整格 $\Lambda$ 中选取一个与 $N$ 无关的固定格点 $z_0 \in \Lambda$, 使其满足 $x(z_0) < 0$, $y(z_0) > d$, 且 $z_0$ 与每个顶点 $w_\mu$ ($1 \leqslant \mu \leqslant r$) 连线的斜率全部是无理数. 为此任取一个额外步 $U_0 = (u_1, u_2) \in V_*$. 因 $A = (1, 0)$, $B = (0, 1)$, $U_0$ 在 $\mathbb{Q}$ 上线性无关, $u_1$ 与 $u_2$ 中至少有一个为无理数. 若 $u_1 \notin \mathbb{Q}$, 对每个顶点 $w_\mu = (x_\mu, y_\mu)$, 至多有一个整数 $k$ 使 $k u_1 - x_\mu \in \mathbb{Q}$, 故可取与 $-u_1$ 同号且绝对值充分大的整数 $k$ 使 $k u_1 < 0$ 且对所有 $\mu$ 均有 $k u_1 - x_\mu \notin \mathbb{Q}$. 随后对每个 $\mu$, 因分母 $k u_1 - x_\mu$ 无理, 至多有一个整数 $\ell$ 使斜率 $(k u_2 + \ell - y_\mu) / (k u_1 - x_\mu)$ 有理, 取充分大的整数 $\ell$ 避开这至多 $r$ 个值并使 $k u_2 + \ell > d$, 令 $z_0 = k U_0 + \ell B \in \Lambda$ 即可. 若 $u_1 \in \mathbb{Q}$, 则必有 $u_2 \notin \mathbb{Q}$, 对称地先取整数 $k$ 使 $k u_2 > d$ 且各 $k u_2 - y_\mu \notin \mathbb{Q}$, 再取负的绝对值充分大的整数 $\ell$ 使 $k u_1 + \ell < 0$ 并避开至多 $r$ 个给出有理斜率的值, 令 $z_0 = k U_0 + \ell A \in \Lambda$ 即可.

以所选 $z_0$ 为公共顶点, 对 $P^+$ 的每条逆时针有向边 $\overrightarrow{w_\mu w_{\mu+1}}$ ($1 \leqslant \mu \leqslant r$, $w_{r+1} = w_1$) 作三角形 $T_\mu = \triangle(z_0, w_\mu, w_{\mu+1})$, 并按有向面积 $(w_\mu - z_0) \wedge (w_{\mu+1} - z_0)$ 的正负号赋予符号 $\varepsilon_\mu \in \{+1, -1, 0\}$. 在一般点上内部连线两两抵消, 有 $1_{P^+} = \sum_{\mu = 1}^r \varepsilon_\mu 1_{T_\mu}$. 对于 $\mu = 1$ 即轴边 $w_1 = (0, 0)$ 到 $w_2 = (d, d)$, 因 $x(z_0) < 0$ 且 $y(z_0) > d$, 有 $(w_1 - z_0) \wedge (w_2 - z_0) = d(y(z_0) - x(z_0)) > 0$, 故 $\varepsilon_1 = +1$. 同时线段 $[z_0, (d, d)]$ 与纵轴 $x = 0$ 的交点纵坐标为 $d + d(y(z_0) - d) / (d - x(z_0)) > d$, 故点 $(0, d) \in T_1$, 由凸性知整个上半正方形 $[0, d]^2 \cap \{y \geqslant x\} \subset T_1$.

放大 $N = 2ma$ 倍后有 $1_{NP^+} = \sum_{\mu = 1}^r \varepsilon_\mu 1_{N T_\mu}$. 对每个 $\mu$, 在放大三角形 $N T_\mu$ 上以 $N z_0$ 为顶点, 用向量 $e_\mu = a(w_\mu - z_0)$ 与 $f_\mu = a(w_{\mu+1} - z_0)$ 作 $2m$ 等分仿射网格

$$
N T_\mu = \big\{ N z_0 + \xi e_\mu + \eta f_\mu \ \big|\ \xi \geqslant 0,\ \eta \geqslant 0,\ \xi + \eta \leqslant 2m \big\}.
$$

按网格线 $\xi \in \mathbb{Z}$, $\eta \in \mathbb{Z}$, $\xi + \eta \in \mathbb{Z}$ 将 $N T_\mu$ 剖分为两族小片. 第一族对应所有满足 $i \geqslant 0$, $j \geqslant 0$, $i + j \leqslant 2m - 2$ 的整数对 $(i, j)$, 共 $m(2m - 1)$ 块平行四边形 $\Pi_{\mu, i, j} = N z_0 + i e_\mu + j f_\mu + [0, e_\mu] + [0, f_\mu]$. 因为 $w_\mu, w_{\mu+1}, z_0 \in \Lambda$ 且 $a \in m\mathbb{N}$, 边向量 $e_\mu, f_\mu$ 均属于 $m\Lambda$ 且为固定格向量的 $a = O(N)$ 倍, 具有长度 $O(N)$ 的 $\pm mU$ 字表示, 同时它们的斜率由 $z_0$ 的取法保证全为固定无理数. 由引理 2, 每块 $D(\Pi_{\mu, i, j}) \equiv D(\Pi_{\mu, 0, 0})$, 而块数 $m(2m - 1)$ 是 $m$ 的倍数且 $m D(\Pi_{\mu, 0, 0}) \equiv 0$, 故这 $m(2m - 1)$ 块平行四边形的总贡献满足 $\sum_{i + j \leqslant 2m - 2} D(\Pi_{\mu, i, j}) \equiv 0$.

第二族对应 $i + j = 2m - 1$ 的一排共 $2m$ 个同向小三角形, 记 $j = \tau$, $i = 2m - 1 - \tau$ ($0 \leqslant \tau < 2m$). 代入 $N z_0 = 2ma z_0$ 化简顶点位置, 第 $\tau$ 个小三角形恰为缩小三角形 $a T_\mu$ 的平移

$$
T_\mu^{(\tau)} = a T_\mu + \omega_{\mu, \tau},\qquad \omega_{\mu, \tau} = a\big( (2m - 1 - \tau) w_\mu + \tau w_{\mu + 1} \big) \in m\Lambda.
$$

每个平移量 $\omega_{\mu, \tau}$ 属于 $m\Lambda$ 且具有长度 $O(N)$ 的 $\pm mU$ 字表示. 当 $\mu \geqslant 2$ 时, $a T_\mu$ 的三条边均是水平边, 竖直边或固定无理斜率边, 满足引理 1, 由引理 2 得 $\sum_{\tau = 0}^{2m - 1} D(T_\mu^{(\tau)}) \equiv 2m D(a T_\mu)$. 当 $\mu = 1$ 时, $w_1 = (0, 0)$, $w_2 = (d, d)$, 平移量为 $\omega_{1, \tau} = (\tau ad, \tau ad)$, 小三角形 $T_1^{(\tau)} = a T_1 + (\tau ad, \tau ad)$ 的底边恰为第 $\tau$ 段对角线轴段, 且包含该段所有待扣的上半方形. 从 $T_1^{(\tau)}$ 中扣去第 $\tau$ 段各个上半方形后得到的区域, 正是从 $a T_1$ 中扣去 $[0, ad]$ 上各个上半方形所得区域 $\widetilde{T}_1$ 沿 $\omega_{1, \tau}$ 的平移 $\widetilde{T}_1 + \omega_{1, \tau}$. 在 $\widetilde{T}_1$ 的边界上, 原先斜率为 $1$ 的长轴边已被替换为水平步长均为 $m$ 且竖直步长均为 $m$ 的阶梯边外加左端一段坐标长度小于 $m$ 的短轴段, 其余两边斜率无理, 完全满足引理 1 中含特殊阶梯边的条件, 避免了在有理斜率 $1$ 的长边上使用无理旋转估计. 由引理 2 对这固定 $2m$ 个平移片求和得 $\sum_{\tau = 0}^{2m - 1} D(\widetilde{T}_1 + \omega_{1, \tau}) \equiv 2m D(\widetilde{T}_1)$. 将 $\mu = 1$ 与 $2 \leqslant \mu \leqslant r$ 合并, 因 $1_{R_1} = 1_{\widetilde{T}_1} + \sum_{\mu = 2}^r \varepsilon_\mu 1_{a T_\mu}$, 即证得 $D(R_0) \equiv 2m D(R_1)$.

第二步将 $R_1$ 与镜像相加并提取余项. 记 $Z$ 上的整值函数 $f = \pi 1_{R_1}$. 在环面 $Z$ 上反射 $S(x, y) = (y, x)$ 良定且 $\pi 1_{S(R_1)} = S f$. 注意算子 $S$ 与 $\partial = T_B - 1$ 不可交换, 事实上 $S T_B = T_A S$, 下文严格保持 $\partial S$ 的顺序. 在一般点上, $R_1$ 与其对角镜像 $S(R_1)$ 无交, 两者的并集恰是从中心对称凸多边形 $aP$ 中扣去了 $\lfloor ad / m \rfloor$ 个完整的 $m \times m$ 斜坐标正方形. 每个完整的 $m \times m$ 斜坐标正方形投影到模 $m$ 环面 $Z$ 上恒为常函数 $1$, 经差分算子 $\partial$ 作用后恒等于 $0$, 故有 $\partial(f + S f) = D(aP)$.

另一方面, 紧凸中心对称多边形 $P$ 的相反平行边成对等长反向, 取每对平行边中的一个有向边向量作 Minkowski 和即恢复 $P$. 将这些生成线段从两条不平行线段起逐条加入, 每次加入新线段时将已有凸多边形朝新方向可见的各边沿新线段扫出内部不交的平行四边形, 便将 $P$ 剖分为固定有限块边向量均属于 $\Lambda$ 的平行四边形. 放大 $a \in m\mathbb{N}$ 倍后, $aP$ 被剖分为固定有限块两边均属于 $a\Lambda \subset m\Lambda$ 且字长 $O(N)$ 的平行四边形. 对每块应用引理 2 的第二部分得 $m D(aP) \equiv 0$, 从而 $m \partial(1 + S) f \equiv 0$. 于是

$$
D(R_0) \equiv 2m D(R_1) = 2m \partial f = m \partial(1 + S) f + m \partial(1 - S) f \equiv m \partial(1 - S) f.
$$

现在在基本域 $(x, y) \in [0, m)^2$ 上将整值函数 $f$ 分解为三项整值函数之和 $f = f_0 + f_1 + e$, 其中

$$
f_0(x, y) = f(\{x\}, y),\qquad f_1(x, y) = f(x, \{y\}) - f(\{x\}, \{y\}),\qquad e = f - f_0 - f_1.
$$

函数 $f_0$ 仅依赖 $\{x\}$ 与 $y$, 故对 $T_A$ 不变, 而 $(S f_0)(x, y) = f(\{y\}, x)$ 仅依赖 $x$ 与 $\{y\}$, 故对 $T_B$ 不变, 即 $\partial S f_0 = 0$. 对称地, $f_1$ 仅依赖 $x$ 与 $\{y\}$, 故 $\partial f_1 = 0$, 而 $(S f_1)(x, y) = f(y, \{x\}) - f(\{y\}, \{x\})$ 仅依赖 $\{x\}$ 与 $y$, 故对 $T_A$ 不变. 因此整值函数 $\psi = m \partial(1 - S)(f_0 + f_1) = m \partial(f_0 - S f_1)$ 对 $T_A$ 不变, 且因最左侧带有 $\partial$, 在每条 $B$ 循环上的和恒为零.

再估计 $e$ 与 $\psi$ 的范数. 当 $y \in [0, 1)$ 即 $y = \{y\}$ 时, 直接代入定义得 $e(x, \{y\}) = 0$. 又因 $\partial f_1 = 0$, 有 $(\partial e)(x, y) = (\partial f)(x, y) - (\partial f)(\{x\}, y) = D(R_1)(x, y) - D(R_1)(\{x\}, y)$. 由引理 1 对 $R_1$ 的各组成分片成立知 $\|\partial e\|_\infty \leqslant \operatorname{osc}_A D(R_1) = o(N)$. 对任意 $y = \{y\} + k$ ($0 \leqslant k < m$), 由 $e(x, \{y\}) = 0$ 沿 $B$ 循环累加差值得 $e(x, \{y\} + k) = -\sum_{\nu = 1}^k (\partial e)(x, \{y\} + \nu)$, 故 $\|e\|_\infty \leqslant (m - 1)\|\partial e\|_\infty = o(N)$. 令 $g = m e$, 则 $g$ 为 $Z$ 上的整值有限多边形函数且 $\|g\|_\infty = m \|e\|_\infty = o(N)$. 同时, 在 $R_1$ 与镜像 $S(R_1)$ 中, 每条竖线与凸多边形 $aP$ 的半块相交后至多再被扣去一个轴上半方形内的连续段, 每列端点数有界, 故 $\|\partial f\|_\infty = O(N)$ 且 $\|\partial S f\|_\infty = O(N)$. 结合 $\psi = m \partial(1 - S) f - \partial(1 - S) g$ 与 $\|g\|_\infty = o(N)$, 得 $\|\psi\|_\infty = O(N) = o(N^2)$. 按引理 2 证明中处理 $\rho$ 的同一公式将 $\psi$ 写成 $P_A \partial h_0$ ($\|h_0\|_\infty = O(N) = o(N^2)$) 并入 $\mathcal{L} F$, 即得命题 1 的分解式. 证毕.

## 6. 镜轴上的局部直条设计与反射项的逐点消去

命题 1 中的余项 $\partial(1 - S) g$ 不能由单侧内部的平移步生成, 必须在对角线镜轴附近通过跨越镜轴的真实直条来逐点调节并消去.

先考察轴上单个斜坐标正方形 $(s, s) + [0, J]^2$, 其中 $J \in m\mathbb{N}$. 暂以左下角 $(s, s)$ 为相对坐标原点, 将点 $(s + \tilde{x}, s + \tilde{y})$ 用相对坐标记为 $(\tilde{x}, \tilde{y}) \in [0, J)^2$. 注意沿对角线平移 $(s, s)$ 与反射 $S$ 可交换, 即 $S((s, s) + (\tilde{x}, \tilde{y})) = (s, s) + (\tilde{y}, \tilde{x})$. 去掉相对小数相等的分界线 $\{\tilde{x}\} = \{\tilde{y}\}$. 对任意一对不相等的相对小数, 将其按大小记为 $0 < \alpha < \beta < 1$. 在相对坐标 $[0, J)^2$ 内, 无序小数对为 $\{\alpha, \beta\}$ 的全体点在 $S$ 下封闭, 且恰好分成互为镜像的两批竖列. 称相对横坐标为 $\alpha + j$ 且相对纵小数为 $\beta$ 的列 ($0 \leqslant j < J$) 为第一批列, 称相对横坐标为 $\beta + k$ 且相对纵小数为 $\alpha$ 的列 ($0 \leqslant k < J$) 为第二批列. 不同无序小数对 $\{\alpha, \beta\}$ 对应的点集互不相交. 在正方形上半部分 $\tilde{y} > \tilde{x}$ 中, 因 $0 < \beta - \alpha < 1$, 第一批第 $j$ 列的点 $(\alpha + j, \beta + \ell)$ 落在轴上方当且仅当 $\ell \geqslant j$, 自轴往上依次为 $\ell = j, j + 1, \ldots, J - 1$. 第二批第 $k$ 列的点 $(\beta + k, \alpha + \ell)$ 落在轴上方当且仅当 $\ell \geqslant k + 1$, 自轴往上第 $i$ 个点 ($i \geqslant 1$) 为 $(\beta + k, \alpha + k + i)$.

给定整数序列 $h_0, h_1, \ldots, h_{J - 1}$, 满足以下四项约束

$$
0 \leqslant h_j < m\quad (0 \leqslant j < J),\qquad h_0 = 0,\qquad h_{J - 1} = m - 1,\qquad h_{j + 1} \leqslant h_j + 1\quad (0 \leqslant j \leqslant J - 2).
$$

在第一批第 $j$ 列 ($0 \leqslant j < J$) 中放置一根沿 $+B$ 方向的真实竖直 $m$ 点直条

$$
\Gamma_j = \big\{ (s + \alpha + j,\ s + \beta + j - i) \ \big|\ h_j - m + 1 \leqslant i \leqslant h_j \big\},
$$

而在第二批列中不另放直条. 我们核验这 $J$ 根真实直条的几何位置与折回记账性质.

第一, 由上升约束 $h_{j + 1} \leqslant h_j + 1$ 可得 $(j + 1) - h_{j + 1} \geqslant j - h_j$, 故序列 $j - h_j$ 随 $j$ 单调不减. 在两端有 $0 - h_0 = 0$ 与 $(J - 1) - h_{J - 1} = J - m$, 所以对一切 $0 \leqslant j < J$ 均有 $0 \leqslant j - h_j \leqslant J - m$. 于是 $\Gamma_j$ 中每一点的相对纵坐标整数部分 $j - i$ 都落在 $[j - h_j, j - h_j + m - 1] \subset [0, J - 1]$ 内, 整根真实直条 $\Gamma_j$ 完全位于正方形 $(s, s) + [0, J)^2 \subset NP$ 内部.

第二, 在 $\Gamma_j$ 中, 指标满足 $h_j - m + 1 \leqslant i \leqslant 0$ 的 $m - h_j$ 个点位于轴上方 $\tilde{y} > \tilde{x}$, 恰好自轴起连续用去了第一批第 $j$ 列的前 $m - h_j$ 个上半点, 该列在上半部分余下的首空位相对坐标为 $(\alpha + j, \beta + j + m - h_j)$. 而指标满足 $1 \leqslant i \leqslant h_j$ 的点位于轴下方 $\tilde{y} < \tilde{x}$. 在为每个 $S$ 镜像对选取唯一代表的核算中, 下半点 $(s + \alpha + j, s + \beta + j - i)$ 已被 $\Gamma_j$ 选入, 故其位于轴上方的镜像点

$$
S(s + \alpha + j,\ s + \beta + j - i) = (s + \beta + j - i,\ s + \alpha + j)
$$

在上半部分被记为已折回占用. 令 $k = j - i$, 由 $0 \leqslant j - h_j \leqslant j - i < j < J$ 知 $0 \leqslant k < J$, 该镜像点恰为第二批第 $k$ 列自轴上方起的第 $i$ 个点 ($i \geqslant 1$). 因为由 $(k, i)$ 可唯一反解出 $j = k + i$, 不同直条的折回点两两不交, 且第二批列与第一批列无交, 故全部真实直条 $\Gamma_0, \ldots, \Gamma_{J - 1}$ 在整个平面上的 $S$ 轨道两两不交.

第三, 固定第二批第 $k$ 列 ($0 \leqslant k < J$), 其轴上方第 $i$ 个点 ($i \geqslant 1$) 被折回占用的充分必要条件是存在 $0 \leqslant j < J$ 满足 $j = k + i$ 且 $h_j \geqslant i$, 即必须同时满足

$$
k + i < J \quad \text{且} \quad h_{k + i} \geqslant i.
$$

此处不等式 $k + i < J$ 不可或缺, 若省略它, 在 $k = J - 1$ 且 $i = 1$ 时就会访问不存在的下标 $h_J$, 除非预先约定将段外 $j \geqslant J$ 处的 $h_j$ 延拓为零. 同时上升限制 $h_{\nu + 1} \leqslant h_\nu + 1$ 也不可或缺. 一旦某个 $i \geqslant 2$ 满足 $k + i < J$ 且 $h_{k + i} \geqslant i$, 则对任意 $1 \leqslant i' < i$, 既有 $k + i' < J$, 又由连续应用 $i - i'$ 次上升限制得 $h_{k + i} \leqslant h_{k + i'} + (i - i')$, 从而 $h_{k + i'} \geqslant i'$. 这保证了第二批第 $k$ 列被折回占用的点也必定构成自轴上方起的一段连续前缀 $1 \leqslant i \leqslant a_k$ ($0 \leqslant a_k \leqslant m - 1$ 且 $k + a_k < J$), 该列余下的首空位相对坐标为 $(\beta + k, \alpha + k + 1 + a_k)$. 若去掉上升限制, 例如取 $m = 3$, $J = 6$ 及序列 $(0, 0, 2, 2, 2, 2)$, 则第二批第 $k = 0$ 列在 $i = 2$ 时有 $h_2 = 2 \geqslant 2$ 被占用, 在 $i = 1$ 时却有 $h_1 = 0 < 1$ 未被占用, 将导致该列余区断开.

第四, 逐项核对单列改变 $h_j$ 时余区投影差分的精确符号. 设在保持四项约束的前提下, 于某段值恒为 $i - 1$ ($1 \leqslant i \leqslant m - 1$) 的常值段内部取满足 $h_{j - 1} = h_j = h_{j + 1} = i - 1$ 的一列 $j$, 将 $h_j$ 从 $i - 1$ 升高为 $i$. 记平面点 $p = (s + \alpha + j, s + \beta + j - i)$, 并以 $[q] = \pi 1_{\{q\}}$ 表示点 $q$ 在环面 $Z$ 上的单位点质量. 当 $h_j$ 从 $i - 1$ 升到 $i$ 时, 真实直条 $\Gamma_j$ 向下移动一格, 失去了轴上方的顶端旧点 $p + mB$ (因 $i - m \leqslant -1 < 0$), 新增了轴下方的底端新点 $p$ (因 $i \geqslant 1$). 在上半部分折回记账下, 已占用点集失去了点 $p + mB$ 并新增了镜像点 $S p$. 因为在模 $m$ 环面 $Z$ 上 $[p + mB] = T_{mB}[p] = [p]$, 已占用点集的投影增加了 $[S p] - [p] = (S - 1)[p]$, 故已占用点集的端点差分增加了 $\partial(S - 1)[p]$. 注意待铺余区是从上半多边形中减去已占用点集, 所以余区端点差分 $D$ 的增量恰为其相反数, 即升高 $h_j$ 从 $i - 1$ 到 $i$ 使余区的 $D$ 增加

$$
+\partial(1 - S)[p],\qquad 1 \leqslant i \leqslant m - 1.
$$

反之, 在值恒为 $i$ ($1 \leqslant i \leqslant m - 1$) 的常值段内部取满足 $h_{j - 1} = h_j = h_{j + 1} = i$ 的一列 $j$, 将 $h_j$ 从 $i$ 降低为 $i - 1$, 这是上述改动的逆过程, 使余区的端点差分 $D$ 增加 $-\partial(1 - S)[p]$. 对照命题 1 中的余项 $+\partial(1 - S) g$, 为了在余区差分中将其抵消为零, 对 $g$ 中的正系数 $+1$ 必须执行降低 $h_j$ 的操作以产生 $-\partial(1 - S)[p]$, 对 $g$ 中的负系数 $-1$ 必须执行升高 $h_j$ 的操作以产生 $+\partial(1 - S)[p]$. 若将正系数误作升高操作则会使误差加倍.

对于环面 $Z$ 上任意给定的标记点 $z$, 写为相对于基准原点 $(s, s)$ 的坐标 $z \equiv (s, s) + (\tilde{x}, \tilde{y}) \pmod{m\mathbb{Z}^2}$ ($\{\tilde{x}\} \neq \{\tilde{y}\}$). 若 $\{\tilde{x}\} > \{\tilde{y}\}$, 利用 $(1 - S)S = -(1 - S)$ 即 $\partial(1 - S)[z] = -\partial(1 - S)[S z]$, 可先将 $[z]$ 换为 $[S z]$ 并将对应系数变号, 从而总可归结为 $0 < \alpha < \beta < 1$ 的情形, 其中 $\alpha = \{\tilde{x}\}$, $\beta = \{\tilde{y}\}$. 此时由相对整数部分 $j_0 = \lfloor \tilde{x} \rfloor \bmod m$ 与 $\ell_0 = \lfloor \tilde{y} \rfloor \bmod m$ 确定差值 $i_0 = (j_0 - \ell_0) \bmod m \in \{0, 1, \ldots, m - 1\}$. 当 $1 \leqslant i_0 \leqslant m - 1$ 时, 直接由上述 $i = i_0$ 且 $j \equiv j_0 \pmod m$ 的单列升降实现. 当 $i_0 = 0$ 时 (包括 $m = 2$ 的情形), 利用 $S T_B = T_A S$ 知 $S P_B = P_A S$, 结合 $\partial P_B = 0$ 与 $\partial P_A = P_A \partial$, 在 $Z$ 上有算子恒等式

$$
\partial(1 - S) P_B = \partial P_B - \partial S P_B = -P_A \partial S.
$$

因为 $P_B[z] = [z] + \sum_{i' = 1}^{m - 1} [z - i' B]$, 上式给出纯整数恒等式

$$
\partial(1 - S)[z] = -\sum_{i' = 1}^{m - 1} \partial(1 - S)[z - i' B] - P_A \partial [S z].
$$

其中 $-P_A \partial [S z]$ 直接并入 $\mathcal{L} F$ 的 $P_A \partial h$ 项, 而其余 $m - 1$ 项的相对纵横整数差模 $m$ 恰好分别为 $i' = 1, \ldots, m - 1$, 全部落入可由常值段内部单列升降实现的范围.

现在将轴上大方形排布到整个对角线 $[0, Nd]$ 上. 先取一个充分大的固定整数 $L \in m\mathbb{N}$ (具体下界在下一节选定分段宽 $W$ 前由留量常数确定, 满足 $L \geqslant 6m$), 令大方形边长 $J = mL \in m^2\mathbb{N}$. 在最右端第 $2m - 1$ 段 $[(2m - 1)ad, Nd]$ 的末端 $(Nd, Nd)$ 处, 先划出一个边长正比于 $N$ 的轴上截断大正方形

$$
Q_{\mathrm{end}} = [Nd - M,\ Nd]^2,\qquad M = m \left\lfloor \frac{\min(ad,\ N c_{\mathrm{right}})}{3m} \right\rfloor \in m\mathbb{N}.
$$

当 $N$ 充分大时 $M \asymp N$, 且 $M < ad / 2$, $M < N c_{\mathrm{right}} / 2$. 因为当 $x \in [Nd - M, Nd]$ 时 $NP^+$ 的上边界恒为水平线 $y = Nd$, 截断大正方形 $Q_{\mathrm{end}}$ 的上半部分恰好等于 $NP^+$ 在 $x \geqslant Nd - M$ 的全部区域. 在 $Q_{\mathrm{end}}$ 内, 对每对相对小数 $0 < \alpha < \beta < 1$, 直接在第一批列将相对纵区间 $[0, M)$ 用 $M / m$ 根真实竖直 $m$ 点直条全部铺满, 第二批列不放直条. 这其中轴上方的点铺满 $Q_{\mathrm{end}}$ 上半部分全部第一批点, 轴下方的点经 $S$ 折回后恰好无重覆盖 $Q_{\mathrm{end}}$ 上半部分全部第二批点. 这一整块 $Q_{\mathrm{end}}$ 已直达上边界 $y = Nd$, 不再在其上方做任何水平改色预铺, 从而将剩余待铺区域的横坐标范围截断为 $[0, Nd - M]$. 用 $Q_{\mathrm{end}}$ 的上半部分替换原先排在 $[Nd - M, Nd]$ 内的那 $M / m$ 个边长 $m$ 的小上半方形, 两者之差是若干完整的 $m \times m$ 斜坐标正方形, 在 $\pi \partial$ 下恒为零, 不改变命题 1 的等式.

在前 $2m - 1$ 段 $[\tau ad, (\tau + 1)ad]$ ($0 \leqslant \tau \leqslant 2m - 2$) 以及最末段剩余区间 $[(2m - 1)ad, Nd - M]$ 内, 将第 5 节已排好的边长 $m$ 的小正方形按每连续 $L$ 个合并为一个边长 $J = mL$ 的大正方形, 每段两端至多剩不足 $L$ 个即有界个边长 $m$ 的小正方形 (这些剩余小正方形直接按第一批列各放 $1$ 根竖直 $m$ 点直条铺掉其上半部分, 段左端长度不足 $m$ 的短轴段上不放轴方形, 留入余区由后续竖条处理). 同样, 每个边长 $mL$ 的大上半方形与原先 $L$ 个边长 $m$ 的小上半方形之差由若干完整的 $m \times m$ 正方形组成, 在 $\pi \partial$ 下为零. 在每一段内, 将合并出的边长 $mL$ 的大正方形沿轴交替设为如下两种类型.

第一种大方形用于提供水平平段, 均匀高度余数及连续零列. 在 $(s, s) + [0, mL]^2$ 内, 先对每对相对小数 $\alpha < \beta$ 在第一批列用 $L$ 根竖直 $m$ 点直条铺满 $[0, mL)$, 折回记账后恰清空整个大上半方形. 此时在固定纵小数的每一轨上, 该方形横跨的连续 $mL$ 列的下一个首空位处于同一水平高度, 具有相同的高度余数 $r_*$. 紧贴该方形上边界上方的余区内, 将这连续 $mL$ 列按横坐标依次分为 $m$ 组, 每组含连续 $L$ 列. 因 $m \mid L$, 在第 $\nu$ 组 ($0 \leqslant \nu < m$) 上叠放 $\nu$ 层沿 $A$ 的水平 $m$ 点直条, 使这 $m$ 组的高度余数依次取遍 $r_* + \nu \bmod m$, 覆盖全部 $m$ 种高度余数. 因每组长 $L$ 被 $m$ 整除, 每个横余类在每种高度余数上恰得 $L / m$ 列, 且其中高度余数为 $0$ 的那一组直接给出长度为 $L$ 的已有连续零列.

第二种大方形用于提供均匀高度余数与反射调节位. 在 $(s, s) + [0, mL]^2$ 内, 按前文取基准序列 $h_j = \lfloor j / L \rfloor$ ($0 \leqslant j < mL$), 即 $0, 1, \ldots, m - 1$ 每个值各连续重复 $L$ 次. 核验未经单列改动时它在两批列上给出的首空位高度余数也严格均匀. 在第一批列中, 首空位相对纵整数部分为 $j + m - h_j$, 固定 $j \equiv j_0 \pmod m$, 第 $\tau$ 个长 $L$ 的常值段 ($0 \leqslant \tau < m$) 内属于该横余类的 $L / m$ 列满足 $h_j = \tau$, 相对高度余数 $j_0 - \tau \bmod m$ 随 $\tau$ 恰取遍 $0, \ldots, m - 1$ 各 $L / m$ 次. 在第二批列中, 首空位相对纵整数部分为 $k + 1 + a_k$. 固定 $k \equiv k_0 \pmod m$, 对任意 $1 \leqslant i \leqslant m - 1$, 令 $j = k + i$, 条件 $0 \leqslant k$, $k + i < mL$ 且 $\lfloor j / L \rfloor \geqslant i$ 等价于 $i L \leqslant j < mL$ (因 $L \geqslant m > i$ 自动保证 $k = j - i > 0$), 在长 $(m - i)L$ 的区间 $[iL, mL)$ 内满足 $j \equiv k_0 + i \pmod m$ 的列数恰为 $(m - i)L / m$. 对 $i = 0$ 总列数为 $L$, 对 $i = m$ 列数为 $0$, 相邻作差知 $a_k = 0, 1, \ldots, m - 1$ 在该横余类中也各恰出现 $L / m$ 次. 加上平移 $(s, s)$ 仅整体置换余类, 均匀性不变. 同时, 与原先 $L$ 个小半方形相比, 无论第一种或未改动的第二种大方形, 其首空位标记计数之差对所有横余类均相同 (即对 $T_A$ 不变) 且每条 $B$ 循环总和为零. 汇总全部 $O(N)$ 个大方形, 过渡后的基准余区总端点差变化量幅度为 $O(N)$, 对 $T_A$ 不变且 $B$ 循环和为零, 并入 $P_A \partial h$ 后命题 1 的等式保持不变.

最后仅在第一轴段 $[0, ad]$ 内的第二种大方形上执行反射余项消去. 第一轴段含有正比于 $N$ 个第二种大方形, 且它们的左下角均与本段首个完整大方形左下角 $(s_0, s_0)$ 相差 $(km, km)$ ($k \in \mathbb{Z}$), 共享同一相对模 $m$ 归属. 将 $g$ 中 $i_0 = 0$ 的项按前述恒等式归约为 $1 \leqslant i_0 \leqslant m - 1$ 后, 单列改动共分 $2m(m - 1)$ 种类型 $(i_0, j_0, \sigma)$, 其中 $1 \leqslant i_0 \leqslant m - 1$, $0 \leqslant j_0 < m$, $\sigma \in \{\text{升}, \text{降}\}$. 将第一轴段的第二种大方形均分为互不相交的 $2m(m - 1)$ 组, 每组仍有正比于 $N$ 个方形. 对每对相对小数 $0 < \alpha < \beta < 1$, 每种类型所需执行的次数不超过 $2m \|g\|_\infty = o(N)$, 当 $N$ 充分大时严格小于该组方形个数. 在分配给类型 $(i_0, j_0, \sigma)$ 的方形内, 对应常值段 ($i_0 - 1$ 或 $i_0$) 除去两端各两列后至少有 $L - 4 \geqslant m$ 列, 取其中横余类为 $j_0$ 的首列, 按方形从左到右编号依次在前所需个数个方形内作单列改动, 同一方形每对小数至多改一列. 全部改动完成后, 所得余区 $R_{\mathrm{axis}}$ 的端点差分精确消去了 $\partial(1 - S) g$, 即满足

$$
D(R_{\mathrm{axis}}) = \mathcal{L} F,\qquad \|F\|_\infty = o(N^2),
$$

且全部第一种大方形提供的长 $L$ 连续零列与各余类留量完整保留, 下边界高度满足 $y_{\mathrm{low}}(x) = x + O(1)$.

## 7. 上端阶梯预铺与固定宽带段的整数流分摊

考察截断区间 $x \in [0, Nd - M]$ 上余区 $R_{\mathrm{axis}}$ 的上边界 $U_{\mathrm{top}}(x) = N u_{\mathrm{top}}(x / N)$. 凹函数 $U_{\mathrm{top}}(x) - x$ 在左端点 $x = 0$ 取值 $N c_{\mathrm{left}}$, 在右端点 $x = Nd - M$ (位于上水平边内部) 取值 $Nd - (Nd - M) = M \asymp N$. 由凹性知在整个 $[0, Nd - M]$ 上统一有线性深度下界 $U_{\mathrm{top}}(x) - x \geqslant \min(N c_{\mathrm{left}}, M) \geqslant c_0 N$, 其中 $c_0 > 0$ 为仅依赖 $P$ 的正常数.

现在对上边界作水平阶梯预铺, 使上端在每段固定宽度内也具备均匀余数与长连续零列. 从左端 $(0, y_0)$ ($y_0 = N c_{\mathrm{left}}$) 到上水平边左端 $(x_1, y_1)$ ($x_1 = N(d - c_{\mathrm{right}})$, $y_1 = Nd$), 若 $x_1 > 0$, 上边界是一条严格递增的凹分段线性斜链, 各段斜率属于有限无理数集 $\Sigma$, 故其逆函数 $x = X(y)$ ($y \in [y_0, y_1]$) 连续严格递增且分段导数有正界 $0 < \kappa_{\max}^{-1} \leqslant X'(y) \leqslant \kappa_{\min}^{-1} < \infty$. 固定充分大的整数 $D_0 \in m^2 \mathbb{N}$, 随后固定远大于 $D_0$ 的实数 $s_0 > 0$. 对满足 $y \in (y_0, y_1)$ 的每一格点行, 从左边界 $X(y)$ 起向右预铺沿 $A$ 的水平 $m$ 点直条, 占据水平坐标长度

$$
d_{\mathrm{up}}(y) = D_0 \left\lfloor \frac{y - y_0}{s_0} \right\rfloor \in m^2 \mathbb{Z}_{\geqslant 0}.
$$

取 $s_0$ 足够大, 使得最大横移 $d_{\mathrm{up}}(y_1) \leqslant \varepsilon_0 N$, 其中固定小常数 $\varepsilon_0 > 0$ 满足 $\varepsilon_0 < c_{\mathrm{right}} / 4$ 且 $\varepsilon_0 \kappa_{\max} < c_0 / 4$. 于是预铺右端 $X(y) + d_{\mathrm{up}}(y) < x_1 + c_{\mathrm{right}} N / 4 < Nd - M$, 不仅严格留在 $[0, Nd - M]$ 内, 还使右端上水平边保留至少 $c_{\mathrm{right}} N / 4$ 的宽度. 同时因 $X(y)$ 严格递增且 $d_{\mathrm{up}}(y)$ 单调不减, 右端点函数 $\widetilde{X}(y) = X(y) + d_{\mathrm{up}}(y)$ 严格递增. 故在每个固定横坐标 $x$ 的列上, 被预铺占据的点集 $\{y \mid X(y) \leqslant x < \widetilde{X}(y)\}$ 恰好是紧贴原上边界 $U_{\mathrm{top}}(x)$ 向下的一个连续前缀, 高度损失至多为 $\varepsilon_0 \kappa_{\max} N < c_0 N / 4$. 每当 $y$ 跨过跳跃高度 $y_\nu = y_0 + \nu s_0$ 时, $\widetilde{X}(y)$ 向右跳宽 $D_0$, 这在新上边界上插入一条横宽恰为 $D_0$ 的水平平段, 相邻新平段之间则是原斜链片段向右平移 $(\nu - 1)D_0$. 若 $x_1 = 0$ 即无斜链, 则跳过此步直接处理上水平边.

在每条新插入的宽 $D_0$ 水平平段上, 以及保留的原上水平边按宽 $D_0$ 切出的各个完整周期段上 (仅最右端剩不足 $D_0$ 的有界余量), 将连续 $D_0$ 列分为 $m$ 组, 每组连续 $D_0 / m \in m\mathbb{N}$ 列, 在第 $\nu$ 组 ($0 \leqslant \nu < m$) 紧贴当前上边界向下再预铺 $\nu$ 层水平 $m$ 点直条. 上端向下预铺一层使上端外首点高度下降一格, 故这 $m$ 组在每个横余类上给全部 $m$ 种上端高度余数各恰 $D_0 / m^2$ 列, 其中高度余数为 $0$ 的一组给出连续 $D_0 / m$ 列的上端已有零列. 当 $N$ 充分大时, 上下端准备完毕后的最终待铺余区 $\Omega \subset [0, Nd - M] \times \mathbb{R}$ 在每一列仍是连续竖直段, 且深度统一满足 $U_{\mathrm{rem}}(x) - L_{\mathrm{rem}}(x) \geqslant c_0 N / 2 = c_1 N$ ($c_1 > 0$).

这里必须核实任意横向前缀 $I = [0, x_*] \subset [0, Nd - M]$ 上余区 $\Omega$ 的上端标记计数 $u_I$ 与下端标记计数 $l_I$ 之差. 在上边界中, 虽然斜链被切成了 $O(N)$ 个斜片, 但第 $\nu$ 个斜片向右平移的距离 $(\nu - 1)D_0$ 是 $m^2$ 的倍数因而属于 $m\mathbb{Z}$. 对任一固定的小数对 $(\alpha, \beta)$ 与横余类 $r_0$, 平移 $(\nu - 1)D_0$ 保持横余类 $r_0$ 及交点高度 $y$ 完全不变. 因此在前缀 $[0, x_*]$ 内去掉所有宽 $D_0$ 的平段后, 落在 $[0, x_*]$ 内的全部斜片该横余类样本列回拼起来, 恰好对应原斜链 $X([y_0, y_1])$ 上同一横余类的单一连续前缀. 由引理 1 对这单一连续前缀只需使用一次无理旋转估计, 其各高度余数频数即为斜片该类列数除以 $m$ 加一致的 $o(N)$, 绝不产生 $O(N)$ 次 $O(1)$ 舍入误差的累加. 同时 $[0, x_*]$ 内完整的宽 $D_0$ 平段严格均匀, 被 $x_*$ 截断的不完整平段至多一段, 误差 $O(1)$. 在下边界中, 第 6 节的完整大方形严格均匀, 段端小方形与短空隙共 $O(1)$ 列, 单列反射改动总数 $o(N)$ 且每次仅动两列, 故 $l_I$ 在同一轨同一横余类的各高度余数上也是总列数除以 $m$ 加一致的 $o(N)$. 上下相减主项精确抵消, 得到一致前缀界

$$
\sup_{0 \leqslant x_* \leqslant Nd - M} \big\| u_{[0, x_*]} - l_{[0, x_*]} \big\|_\infty = o(N).
$$

此外, 上端全部水平预铺前后的上端总列端数均为 $O(N)$, 故上端预铺对整张图端点总差 $D$ 的改变量幅度为 $O(N)$, 且因由水平 $m$ 点条组成而对 $T_A$ 不变并在每条 $B$ 循环上和为零, 并入 $P_A \partial h$ 后幅度仍为 $o(N^2)$. 我们进一步利用恒等式 $T_{mU} - 1 = P_U (T_U - 1)$, 将算子 $\mathcal{L} F$ 中的 $(T_{mU} - 1) \partial g_U$ 改写为 $P_U \partial \tilde{g}_U$, 其中 $\tilde{g}_U = (T_U - 1) g_U$ 仍为整值多边形函数且 $\|\tilde{g}_U\|_\infty \leqslant 2 \|g_U\|_\infty = o(N^2)$. 仍以 $F = ((\tilde{g}_U)_{U \in V_*}, h)$ 记系数函数组, 并重记 $\mathcal{L} F = \sum_{U \in V_*} P_U \partial \tilde{g}_U + P_A \partial h$, 则整张余区 $\Omega$ 满足

$$
D(\Omega) = u_{[0, Nd - M]} - l_{[0, Nd - M]} = \mathcal{L} F = \sum_{U \in V_*} P_U \partial \tilde{g}_U + P_A \partial h,\qquad \|F\|_\infty = o(N^2).
$$

现在按严格无循环的次序锁定所有固定参数. 令关联常数 $C_1 = 2ms + 2m + 4$, 每端预留连续零列长度 $L_{\mathrm{zero}} = 6m$, 单标记安全留量常数 $C_{\mathrm{safe}} = 2 L_{\mathrm{zero}} + 2 C_1 + 2m$. 随后取轴方形倍数 $L = 6m \geqslant L_{\mathrm{zero}}$, 上端平段周期 $D_0 = 6m^2$ (使 $D_0 / m = 6m \geqslant L_{\mathrm{zero}}$), 并按前述深度条件固定 $s_0$. 此时下端相邻两个第一种大方形的横向间距与上端相邻两条宽 $D_0$ 平段的横向间距均有仅依赖 $m, V, P$ 的固定常数上界. 接着取分段宽度 $W > 4m \max_{U \in V} |U_x| + 24m$ 充分大, 使得任何宽度至少为 $W$ 的横区间内, 下端至少包含两个完整的第一种大方形且上端至少包含两条完整的宽 $D_0$ 改色平段, 从而上下端在靠左与靠右处可各选出一段互不相交的长 $L_{\mathrm{zero}}$ 的已有连续零列, 且除去这两段零列外, 每条轨上全部 $m^2$ 种标记在上下端的出现次数均严格大于 $C_{\mathrm{safe}}$. 最后在 $L_{\mathrm{zero}}, C_{\mathrm{safe}}, L, D_0, s_0, W$ 全部固定后, 取全局尺度 $N \in 2m^2 \mathbb{N}$ 充分大.

令总横宽 $W_{\mathrm{tot}} = Nd - M \asymp N$, 段数 $K = \lfloor W_{\mathrm{tot}} / W \rfloor \asymp N$. 将 $[0, W_{\mathrm{tot}}]$ 切分为 $K$ 段, 前 $K - 1$ 段为 $I_i = [(i - 1)W, iW)$ ($1 \leqslant i \leqslant K - 1$), 末段为 $I_K = [(K - 1)W, W_{\mathrm{tot}}]$ (宽在 $[W, 2W)$ 内). 记第 $i$ 段内 $\Omega$ 的上下端标记计数为 $u_i, l_i$, 段差 $d_i = u_i - l_i$. 对 $F$ 的每个分量逐点取整定义

$$
F_i = \left\lfloor \frac{i F}{K} \right\rfloor - \left\lfloor \frac{(i - 1) F}{K} \right\rfloor\quad (1 \leqslant i \leqslant K),\qquad E_i = \sum_{\nu = 1}^i d_\nu - \mathcal{L} \left\lfloor \frac{i F}{K} \right\rfloor\quad (0 \leqslant i \leqslant K).
$$

由 $\|F\|_\infty = o(N^2)$ 与 $K \asymp N$ 得 $\max_i \|F_i\|_\infty \leqslant \|F\|_\infty / K + 1 = o(N)$. 同时 $E_0 = 0$, $E_K = D(\Omega) - \mathcal{L} F = 0$. 对 $1 \leqslant i < K$, 由一致前缀界知 $\|\sum_{\nu = 1}^i d_\nu\|_\infty = o(N)$ 且 $\|D(\Omega)\|_\infty = o(N)$, 又 $\|\mathcal{L} \lfloor i F / K \rfloor - (i / K) \mathcal{L} F\|_\infty \leqslant \|\mathcal{L}\|_{\infty \to \infty} \leqslant 2m(s + 1) = O(1)$, 故 $\max_i \|E_i\|_\infty = o(N)$. 在前缀差 $\sum_{\nu = 1}^i d_\nu$ 中每一列给出同一横坐标的一进一出, 在 $\mathcal{L} \lfloor i F / K \rfloor$ 中取整位于算子 $\partial$ 内部, 故 $E_i$ 在每条 $B$ 循环上总和恒为零. 在每条 $B$ 循环上取整值部分和 $e_i(x, y_0 + k) = -\sum_{\nu = 1}^k E_i(x, y_0 + \nu)$ ($1 \leqslant i < K$, $e_0 = e_K = 0$), 即得 $\partial e_i = E_i$ 且 $\max_i \|e_i\|_\infty \leqslant (m - 1)\max_i \|E_i\|_\infty = o(N)$. 相邻两式相减, 每一段 $1 \leqslant i \leqslant K$ 均满足精确整数守恒式

$$
d_i = u_i - l_i = \sum_{U \in V_*} P_U \partial \tilde{g}_{U, i} + P_A \partial h_i + \partial e_i - \partial e_{i - 1}.
$$

取总轮数 $R = \max(1,\ \max_i \|F_i\|_\infty,\ \max_i \|e_i\|_\infty) = o(N)$. 将所有段与界面的整数动作分 $R$ 轮执行 ($r = 1, \ldots, R$), 规定每个系数位置 $f$ (即某段或界面某标记处的 $\tilde{g}_{U, i}(z)$, $h_i(z)$, $e_i(z)$) 截至第 $r$ 轮结束时累计完成 $\lfloor r f / R \rfloor$ 次净动作. 因 $|f| \leqslant R$, 每轮同一系数位置至多触发 $1$ 次单位动作, 而在第 $r$ 轮中途任意两个完整动作之间, 任一位置已执行次数与精确比例 $(r / R) f$ 相差至多 $2$. 对第 $i$ 段的任一固定标记 $w \in Z$, 统计上述守恒式右边能读写标记 $w$ 的系数位置数目. 每个 $P_U \partial [z] = \sum_{\tau = 0}^{m - 1} ([z + \tau U + B] - [z + \tau U])$ 涉及 $z \in \{w - \tau U, w - \tau U - B \mid 0 \leqslant \tau < m\}$ 共 $2m$ 个位置, $s$ 个方向合计 $2ms$ 个位置, $P_A \partial h_i$ 涉及 $2m$ 个位置, 左右界面 $\partial e_i$ 与 $-\partial e_{i - 1}$ 各涉及 $\{w, w - B\}$ 共 $2$ 个位置, 总计恰为 $C_1 = 2ms + 2m + 4$ 个位置. 因此在任一轮中途任意两个完整动作之间, 第 $i$ 段内标记 $w$ 的现有列数恒不少于

$$
l_i(w) + \frac{r}{R} \big( u_i(w) - l_i(w) \big) - 2 C_1 \geqslant \min\big( l_i(w),\ u_i(w) \big) - 2 C_1.
$$

这一留量损失 $2 C_1$ 完全不依赖 $W$ 与 $N$.

## 8. 已有零列滑移, 四角交换与实际无重高度控制

现在将上一节的整数动作转化为从下向上无重加铺真实 $m$ 点直条的几何过程. 首先在进入第 $1$ 轮前, 对每段 $I_i$ 与每条轨 $(\{x\}, \{y\})$, 将该段内预先选定的左右两段长 $L_{\mathrm{zero}} = 6m$ 的下端已有连续零列分别滑移至紧贴 $I_i$ 的左端点与右端点. 这里严禁把任意连续 $m$ 个非零同高度余数列铺横条改成零列, 因为那会篡改按横余类区分的环面标记计数. 例如当 $m = 2$ 时, 同一轨上相邻两列横余类分别为 $0$ 与 $1$, 若将高度余数 $(1, 1)$ 铺一条横条改为 $(0, 0)$, 就会消耗标记 $(0, 1), (1, 1)$ 并产成 $(0, 0), (1, 0)$, 破坏段差守恒式.

正确的滑移只利用同一轨上沿 $A$ 连续 $m + 1$ 列的基本跳跃 $(a, 0^m) \leftrightarrow (0^m, a)$. 具体而言, 当连续 $m + 1$ 列的高度余数为 $(a, 0, \ldots, 0)$ ($1 \leqslant a < m$, $a = 0$ 时无需操作), 先将后 $m$ 个零列用竖条补齐同一高度并叠放 $a$ 层水平 $m$ 点条变为 $(a^{m+1})$, 紧接着将前 $m$ 列用竖条补齐同一高度并叠放 $m - a$ 层水平 $m$ 点条使前 $m$ 列高度余数变回 $0$, 即得 $(0, \ldots, 0, a)$. 反向 $(0^m, a) \to (a, 0^m)$ 对称可得. 在这次跳跃中, 值 $a$ 从横坐标 $x_0$ 移至 $x_0 + m$, 横余类完全不变, 其余 $m$ 个零位仍遍历全部 $m$ 个横余类各一次, 故段内全部 $m^2$ 个环面标记的计数分布严格不变. 反复使用该跳跃即可把已有长 $L_{\mathrm{zero}}$ 零段滑至段的两端. 对上端目标状态 $u_i$ 也同样将两端的长 $L_{\mathrm{zero}}$ 上端零段滑至段端作为整理后目标计数 (计数分布仍为 $u_i$), 等第 $R$ 轮结束且逐列对准整理后目标后, 再按反序用向上加铺横条的正向跳跃执行上端滑移的模 $m$ 逆操作即可对准原上端 $u_i$. 在全部轮次中, 两端共 $2 L_{\mathrm{zero}}$ 列零段仅作操作间的临时借位并在每次动作结束时原样归还, 故中间非预留区每个标记的可用输入列数始终大于 $(C_{\mathrm{safe}} - 2 C_1) - 2 L_{\mathrm{zero}} = 2m \geqslant 4$, 所需输入恒充足.

接下来构造同轨同横余类内任意排列的核心操作, 即沿 $A$ 相距 $m$ 步的两列 $p$ 与 $p + mA$ 的四角交换, 要求中间 $m - 1$ 列 $p + iA$ ($1 \leqslant i \leqslant m - 1$) 的高度余数全程不变. 任取一个额外步 $Y_* \in \pm V_*$, 当 $p$ 靠近段左端且 $Y_{*, x} \neq 0$ 时取符号使 $Y_{*, x} > 0$, 靠近右端时使 $Y_{*, x} < 0$, 使局部网格横坐标全部留在本段内. 考察 $(m + 1) \times (2m + 1)$ 局部列网格

$$
p_{i, j} = p + i A + j Y_*,\qquad 0 \leqslant i \leqslant m,\quad 0 \leqslant j \leqslant 2m,
$$

并以 $p_{i, j}$ 作为第 $(i, j)$ 列的局部高度零点, 即首空点 $p_{i, j} + k B$ 的局部余数定义为 $k \bmod m$. 在同一行 $j$ 内, $p_{i, j}$ 随 $i$ 只差整数个 $A$, 局部零对应的绝对高度余数是仅依赖 $j$ 的常数 $r_j \in \{0, \ldots, m - 1\}$. 因为 $A, B, Y_*$ 在 $\mathbb{Q}$ 上线性无关, 对 $0 \leqslant j \leqslant 2m$, 这 $2m + 1$ 行的小数对 $(\{p_x + j Y_{*, x}\}, \{p_y + j Y_{*, y}\})$ 两两互不相同, 否则若 $j_1 \neq j_2$ 小数对相同将推出 $(j_1 - j_2) Y_* \in \mathbb{Z} A + \mathbb{Z} B$, 矛盾. 因此辅助行 $1 \leqslant j \leqslant 2m$ 分属 $2m$ 条互不相同的辅助轨, 且均与底行 $j = 0$ 所在的工作轨不同.

四角交换按三步执行. 第一步, 对每个 $1 \leqslant j \leqslant 2m$, 在第 $j$ 条辅助轨上从段端零段沿 $A$ 滑入连续 $2m$ 个绝对零列覆盖住 $0 \leqslant i \leqslant m$ 这 $m + 1$ 列 (多余 $m - 1$ 列连在借入侧, 全程不触碰 $j = 0$ 工作轨), 再在这连续 $2m$ 列上补平叠放 $r_j$ 层水平 $m$ 点条, 使整个上半辅助矩形 $\{0 \leqslant i \leqslant m,\ 1 \leqslant j \leqslant 2m\}$ 的所有列变为局部余数 $0$. 第二步, 设 $(0, 0)$ 与 $(m, 0)$ 的局部余数分别为 $a$ 与 $c$. 沿真实步 $Y_*$ 同样成立连续 $m$ 个相同局部余数的改色与基本跳跃 $(a, 0^m) \leftrightarrow (0^m, a)$. 先沿左竖列 $i = 0$ 与右竖列 $i = m$ 分别将 $(0, 0)$ 的 $a$ 与 $(m, 0)$ 的 $c$ 跨过 $m$ 个局部零跳至 $(0, m)$ 与 $(m, m)$, 底端两角变为 $0$. 此时在正方形四角 $(0, m)$, $(m, m)$, $(0, 2m)$, $(m, 2m)$ 上, 按左下, 右下, 左上, 右上的顺序记录局部余数, 初始为 $(a, c, 0, 0)$. 依次沿左竖边向上跳跃得 $(0, c, a, 0)$, 沿下横边向左跳跃得 $(c, 0, a, 0)$, 沿上横边向右跳跃得 $(c, 0, 0, a)$, 沿右竖边向下跳跃得 $(c, a, 0, 0)$, 每次跨越的 $m$ 个位置均为局部零. 随后沿 $i = 0$ 与 $i = m$ 将 $(0, m)$ 的 $c$ 与 $(m, m)$ 的 $a$ 跳回 $(0, 0)$ 与 $(m, 0)$. 第三步, 此时上半辅助矩形已全部恢复为局部零, 在每条辅助轨上叠放 $(m - r_j) \bmod m$ 层水平条恢复为绝对零列并按逆序滑回段端零段原位. 至此中间 $m - 1$ 列与全部辅助轨均原样未动, 而 $p$ 与 $p + mA$ 完成了对调. 在有界宽段内对相邻同余列串联至多 $2(3W / m) + 1 = O(1)$ 次四角交换, 即可对调任意两同横余类列.

有了同横余类对换, 守恒式中的三类单位动作全部得以几何实现. 对 $+P_A \partial [z]$ (或 $-P_A \partial [z]$), 在第 $i$ 段同一轨的 $m$ 个横余类中各取一个标记为 $z + \tau A$ (负号取 $z + \tau A + B$) 的列换至相邻 $m$ 列, 竖条补齐同一高度后铺 $1$ 层 (负号铺 $m - 1$ 层) 水平 $m$ 点条, 输出恰为 $z + \tau A + B$ (负号为 $z + \tau A$), 再撤回排列. 对 $+P_U \partial [z]$ (或 $-P_U \partial [z]$, $U \in V_*$), 因 $A, B, U$ 有理无关, $z + \tau U$ ($0 \leqslant \tau < m$) 分属 $m$ 条不同的轨, 在段中部选提升点 $p_0$ ($[p_0] = z$), 在该 $m$ 条轨各自对应的横余类中取标记为 $z + \tau U$ (负号取 $z + \tau U + B$) 的列换至 $p_0 + \tau U$, 局部同余保证可用竖条补齐到共线点列 $p_0 + k_{\max} B + \tau U$, 在其上铺 $1$ 层 (负号叠放 $m - 1$ 层) 沿方向 $U$ 的真实 $m$ 点直条, 再撤回各轨排列. 对跨界面项 $\partial e_i$ 的一个单位, 在第 $i$ 段与第 $i + 1$ 段合并成的宽不超过 $3W$ 的区间内, 因 $[z]$ 与 $[z + B]$ 在模 $m$ 环面 $Z$ 中具有完全相同的轨与横余类, 直接用一次同横余类对换将第 $i$ 段的 $z$ 与第 $i + 1$ 段的 $z + B$ 交换即可.

为统一控制全局耗高, 将每轮动作并发分批执行. 段内动作在各段间互不跨段可全体并行, 跨段界面动作按奇偶段对 $(I_1, I_2), (I_3, I_4), \ldots$ 与 $(I_2, I_3), (I_4, I_5), \ldots$ 分两批并行. 在同批内按固定有限种方向, 模 $1$ 标记位置及正负号依次枚举. 一条起始轨 $\theta_0 = (\{x\}, \{y\}) \in (\mathbb{R} / \mathbb{Z})^2$ 发起一次完整动作时所读写的全体轨相对 $\theta_0$ 的位移集 $\Delta_{\mathrm{tr}} \subset (\mathbb{R} / \mathbb{Z})^2$ 是仅依赖 $m, V$ 的固定有限集. 记有限差集 $\Delta_{\mathrm{tr}} - \Delta_{\mathrm{tr}}$ 中所有非零元在平坦环面 $(\mathbb{R} / \mathbb{Z})^2$ 上的最小欧氏距离为 $\delta_{\min} > 0$, 取整数 $M_{\mathrm{col}} > 2\sqrt{2} / \delta_{\min}$, 将 $[0, 1)^2$ 均分为 $M_{\mathrm{col}}^2$ 个半开小方格染成 $M_{\mathrm{col}}^2$ 种颜色. 同色小方格内任意两条不同起始轨距离小于 $\delta_{\min} / 2$, 它们读写轨集合的交集必为空, 故可完全并行且互不干扰. 每轮因此只需与 $N$ 无关的固定常数个并行子步. 第 $R$ 轮结束后各段标记计数与整理后上端目标完全一致, 用有界次同余对换逐列对准后再反序执行上端零段滑移的逆操作, 每列首空点即与上端外首点高度模 $m$ 全同余.

最后核算实际高度消耗. 取参考直线 $L_{\mathrm{ref}}(x) = x$, 初始时所有列首空点满足 $y(x) \leqslant x + H_0$ ($H_0 = O(1)$). 设某并行子步前统一有 $y(x) \leqslant x + H_{\mathrm{cur}}$. 该子步中互不相交的各组 $m$ 列分别沿某步 $U = (U_x, U_y) \in \pm V$ 补平并加铺 $r_0 \leqslant m - 1$ 层直条. 对任一组列 $x_\tau = x_0 + \tau U_x$ ($0 \leqslant \tau < m$), 设当前首空点高度为 $y_\tau$, 局部同余保证 $a_* = \max_{0 \leqslant \nu < m} (y_\nu - \nu U_y) = y_{\nu_*} - \nu_* U_y$ 满足 $(a_* + \tau U_y) - y_\tau$ 均为 $m$ 的非负整数倍, 由竖直 $m$ 点条无重补平后叠放 $r_0$ 层条, 新高度为

$$
y_\tau^{\mathrm{new}} = y_{\nu_*} + (\tau - \nu_*) U_y + r_0 \leqslant x_{\nu_*} + H_{\mathrm{cur}} + (m - 1)|U_y| + m - 1 \leqslant x_\tau + H_{\mathrm{cur}} + (m - 1)\big( |U_x| + |U_y| + 1 \big).
$$

即每个并行子步使相对 $x$ 的高度上界至多增加固定常数 $C_{\mathrm{inc}} = (m - 1) \max_{U \in V} (|U_x| + |U_y| + 1)$. 全程共 $O(1 + R) = o(N)$ 个并行子步, 结束时每列最终高度满足 $y^{\mathrm{final}}(x) \leqslant x + H_0 + O(1 + R) C_{\mathrm{inc}} = x + o(N)$. 当 $N$ 充分大时该值严格小于剩余上边界 $U_{\mathrm{rem}}(x) \geqslant x + c_1 N$, 且每列剩余差值 $U_{\mathrm{rem}}(x) - y^{\mathrm{final}}(x)$ 非负并被 $m$ 整除, 直接用竖直 $m$ 点直条将每列剩余部分铺满即得无重覆盖.

## 9. 从一般点回到有限个实心闭多边形之并

现在将各代表面上的局部构造汇总回原欧氏平面上的闭正 $6t$ 边形 $\mathcal{Q}_N$, 并给出从一般点覆盖回到有限个实心闭多边形之并的严格拓扑证明.

在尺度 $N \in 2m^2 \mathbb{N}$ 充分大并固定之后, 切回原欧氏平面. 情形一的平行四边形代表面上所用的直条步向本身属于 $V$. 情形二的对称八边形代表面上, 斜坐标 $(x, y)$ 还原为真实平面点 $x_0(F) + x X + y Y$, 横步 $A$ 与纵步 $B$ 即为真实单位步 $X, Y \in V$, 额外步即为 $V \setminus \{\pm X, \pm Y\}$ 中的真实单位向量. 在轴上大方形与小方形中, 越过镜轴落入下半块的直条点仅在记账时通过反射 $\mathcal{S}$ 折回上半块以核对每个镜像对只用一次, 此时它们与上半余区 $\Omega$ 中铺设的所有直条无重覆盖整个上半块. 在实际选取代表直条时, 我们保留折回前位于原八边形面 $F \subset \mathcal{Q}_N$ 内部的完整真实直条, 于是所选直条的全部点均落在 $F$ 内且恰从 $F$ 的每个一般 $\mathcal{S}$ 轨道中选出唯一代表.

因为尺度 $N$ 已经固定, 整个构造过程只涉及有界区域内固定有限多次仿射线性不等式比较, 包括三维上表面投影面及局部平行四边形面的边界, 局部斜坐标在有界区域内的整数网格线 $x \in \mathbb{Z}$ 与 $y \in \mathbb{Z}$, 小数相等线 $\{x\} = \{y\}$, 横向分段分界线与轴方形及上端平段周期分界线, 轨染色网格的 $M_{\mathrm{col}}^2$ 个半开方格分界线, 有限多边形整值函数 $g$ 与 $F$ 及其比例取整 $\lfloor i F / K \rfloor$ 的分段常值边界线, 有界宽段内按从左到右顺序选取可用输入列的分界线, 以及有限个并行子步中计算最大值 $a_* = \max_\nu (y_\nu - \nu U_y)$ 时的相等比较线. 记上述全部有限条原始判定直线与 $\mathcal{Q}_N$ 外边界直线及 $H$ 中全部反射镜轴的并集为 $\mathcal{H}_0$, 再取 $\mathcal{H}_0$ 在本构造各步实际比较所涉及的有限次格点平移, 局部反射及群 $H$ 作用下的全部像与逆像之并, 记为 $\mathcal{H}_1$. 有限条直线经有限多个仿射等距变换作用后的像与逆像仍是有限条直线, 故 $\mathcal{H}_1$ 是平面上有限条直线的并集且满足 $H(\mathcal{H}_1) = \mathcal{H}_1$. 在各代表面的构造中, 方向为 $U \in V$ 的直条未删线前的首点区域 $P_U^*$ 由 $\mathcal{H}_1$ 中的有限条直线围成, 现从 $P_U^*$ 中把参与该直条的任一点 $p + iU$ ($0 \leqslant i < m$) 或其 $H$ 像 $h(p + iU)$ ($h \in H$) 触及 $\mathcal{H}_1$ 的起点 $p$ 全部删去, 即令 $P_U = P_U^* \setminus \bigcup_{i = 0}^{m - 1} (\mathcal{H}_1 - iU)$. 因为 $H(\mathcal{H}_1) = \mathcal{H}_1$, 条件 $h(p + iU) \in \mathcal{H}_1$ 等价于 $p \in \mathcal{H}_1 - iU$, 所删集合仍包含在有限条直线的并集中, 故每个 $P_U$ 是有限个两两不交的有界开凸多边形单元之并. 在 $P_U$ 的每一个开凸多边形单元上, 构造该首点及其整根直条所涉及的全部输入比较均不触及任何分界线从而恒定有效, 且对一切 $p \in P_U$, $0 \leqslant i < m$ 与 $h \in H$, 点 $h(p + iU)$ 均严格避开 $\mathcal{H}_1$.

为核实各开集分片无重并由此定义一般点集 $\mathcal{Q}_N^\circ$, 取由有限群 $H$ 与沿有限集 $V$ 的全部平移共同生成的平面等距变换可数群 $\Gamma$, 记 $\mathcal{G} = \mathcal{Q}_N \setminus \bigcup_{\gamma \in \Gamma} \gamma(\mathcal{H}_1)$. 可数条直线的并集在平面上测度为零且在 $\mathbb{R}^2$ 上对 $\Gamma$ 不变, 故 $\mathcal{G}$ 在 $\mathcal{Q}_N$ 的任意非空开子集中均稠密且 $\overline{\mathcal{G}} = \mathcal{Q}_N$, 同时 $\mathcal{G}$ 中的点在构造涉及的一切平移与 $H$ 作用下从不触及 $\mathcal{H}_1$ 中的任何判定线. 因此第 2 节至第 8 节的实际无重代表直条构造在 $\mathcal{G}$ 上逐点精确成立, 对每个 $w \in \mathcal{G}$, 其轨道 $H w \subset \mathcal{G}$ 中恰有一点被选为某根直条的点 $p + iU$ ($U \in V$, $0 \leqslant i < m$, $p \in P_U^*$), 且整根直条的 $m$ 个点均在代表面从而在 $\mathcal{Q}_N$ 内, 由 $\bigcup_{\gamma \in \Gamma} \gamma(\mathcal{H}_1)$ 的 $\Gamma$ 不变性知对一切 $0 \leqslant \nu < m$ 均有 $p + \nu U \in \mathcal{G} \subset \mathcal{Q}_N \setminus \mathcal{H}_1$, 故 $p \in P_U$, 这给出 $\mathcal{G} \subset \bigcup_{h \in H} \bigcup_{U \in V} \bigcup_{i = 0}^{m - 1} h(P_U + iU)$. 在 $P_U$ 的每个开凸多边形单元 $\Delta$ 上, 因 $\Delta \cap \mathcal{G}$ 在 $\Delta$ 中稠密且对应真实直条的 $H$ 像满足 $h((\Delta \cap \mathcal{G}) + iU) \subset \mathcal{Q}_N$, 取闭包并结合开集 $h(\Delta + iU)$ 避开含于 $\mathcal{H}_1$ 的 $\mathcal{Q}_N$ 边界线, 得 $h(P_U + iU) \subset \operatorname{int}(\mathcal{Q}_N) \setminus \mathcal{H}_1$. 若两组不同指标 $(h_1, U_1, i_1) \neq (h_2, U_2, i_2)$ 对应的开集 $h_1(P_{U_1} + i_1 U_1)$ 与 $h_2(P_{U_2} + i_2 U_2)$ 相交, 交集为 $\mathcal{Q}_N$ 中的非空开集, 必含一点 $w_1 \in \mathcal{G}$, 进而两组对应首点均属于 $\mathcal{G}$, 这与构造在 $\mathcal{G}$ 上每个 $H$ 轨道恰取一点且各直条无重相矛盾. 于是集族 $\{h(P_U + iU) \mid h \in H,\ U \in V,\ 0 \leqslant i < m\}$ 两两不交. 现令 $\mathcal{R} = \bigsqcup_{U \in V} \bigsqcup_{i = 0}^{m - 1} (P_U + iU)$, 并将一般点集定义为这些整条的 $H$ 饱和 $\mathcal{Q}_N^\circ = \bigsqcup_{h \in H} h(\mathcal{R})$. 由此定义的 $\mathcal{Q}_N^\circ$ 是 $\mathcal{Q}_N$ 内有限个两两不交的有界开凸多边形之并, 满足 $H(\mathcal{Q}_N^\circ) = \mathcal{Q}_N^\circ$, 避开边界直线与全部反射镜轴, 无须要求平移不变性. 由 $\mathcal{G} \subset \mathcal{Q}_N^\circ \subset \mathcal{Q}_N$ 及 $\overline{\mathcal{G}} = \mathcal{Q}_N$ 立得 $\overline{\mathcal{Q}_N^\circ} = \mathcal{Q}_N$, 且差集 $\mathcal{Q}_N \setminus \mathcal{Q}_N^\circ$ 包含于组成 $\mathcal{Q}_N^\circ$ 的有限个开凸多边形的边界支撑直线与 $\mathcal{H}_1$ 合并而成的有限条直线并集 $\mathcal{H}$ 内, 完全满足第 1 节对 $\mathcal{Q}_N^\circ$ 与 $P_U$ 的全部条件. 代入第 1 节的统一反向运动公式, 开原型集 $Q^\circ$ 是有限个两两不交的非空有界开凸多边形 $\Delta_1^\circ, \ldots, \Delta_{M_0}^\circ$ 之并. 因 $\mathcal{Q}_N^\circ$ 非空且被 $2mt$ 个 $Q^\circ$ 的等距像覆盖, 必有 $M_0 \geqslant 1$. 定义闭原型集为闭包

$$
Q = \overline{Q^\circ} = \bigcup_{\alpha = 1}^{M_0} \overline{\Delta_\alpha^\circ}.
$$

每个非空有界开凸多边形的闭包 $\overline{\Delta_\alpha^\circ}$ 都是实心闭多边形, 故 $Q$ 是有限个实心闭多边形之并. 对每个 $c \in C$ 与 $0 \leqslant j < m$, 第 1 节已证等距像 $\Phi_{c, j}(Q^\circ) \subset \mathcal{Q}_N^\circ \subset \mathcal{Q}_N$. 因 $\Phi_{c, j}$ 是平面同胚且 $\mathcal{Q}_N$ 为闭集, 有 $\Phi_{c, j}(Q) = \overline{\Phi_{c, j}(Q^\circ)} \subset \mathcal{Q}_N$. 对等式 $\bigcup_{c \in C,\ 0 \leqslant j < m} \Phi_{c, j}(Q^\circ) = \mathcal{Q}_N^\circ$ 两边取闭包, 利用有限并的闭包等于闭包的有限并, 立即得到

$$
\bigcup_{c \in C,\ 0 \leqslant j < m} \Phi_{c, j}(Q) = \overline{\mathcal{Q}_N^\circ} = \mathcal{Q}_N.
$$

再证明当 $(c_1, j_1) \neq (c_2, j_2)$ 时, 两份 $\Phi_{c_1, j_1}(Q)$ 与 $\Phi_{c_2, j_2}(Q)$ 的内部不相交. 假设不然, 令

$$
W_0 = \operatorname{int}\big( \Phi_{c_1, j_1}(Q) \big) \cap \operatorname{int}\big( \Phi_{c_2, j_2}(Q) \big),
$$

则 $W_0$ 是 $\mathbb{R}^2$ 中的非空开集. 注意差集 $Q \setminus Q^\circ = \bigcup_{\alpha = 1}^{M_0} \overline{\Delta_\alpha^\circ} \setminus \bigcup_{\alpha = 1}^{M_0} \Delta_\alpha^\circ \subset \bigcup_{\alpha = 1}^{M_0} \partial \Delta_\alpha^\circ$ 包含在有限个多边形的边界即有限条直线的并集中. 经等距变换 $\Phi_{c_1, j_1}$ 与 $\Phi_{c_2, j_2}$ 作用后, 并集 $\Phi_{c_1, j_1}(Q \setminus Q^\circ) \cup \Phi_{c_2, j_2}(Q \setminus Q^\circ)$ 仍然包含在平面上有限条直线的并集中. 平面上的非空开集 $W_0$ 不可能被有限条直线覆盖, 故在 $W_0$ 中必存在一点 $w_*$ 不在该有限条直线并集内. 因 $W_0 \subset \Phi_{c_1, j_1}(Q) \cap \Phi_{c_2, j_2}(Q)$, 该点 $w_*$ 必同时属于 $\Phi_{c_1, j_1}(Q^\circ)$ 与 $\Phi_{c_2, j_2}(Q^\circ)$, 这与第 1 节已证的当 $(c_1, j_1) \neq (c_2, j_2)$ 时 $\Phi_{c_1, j_1}(Q^\circ) \cap \Phi_{c_2, j_2}(Q^\circ) = \varnothing$ 矛盾. 因此全部 $2mt$ 份 $\Phi_{c, j}(Q)$ 的内部两两不交.

最后, 任意给定的闭正 $6t$ 边形 $\mathcal{Q}$ 均可表示为 $\mathcal{Q} = \Psi(\mathcal{Q}_N)$, 其中 $\Psi(z) = \lambda \rho(z) + w_0$ 是由正缩放因子 $\lambda > 0$, 平面正交变换 $\rho$ 与平移 $w_0$ 复合而成的平面相似变换. 取最终原型集为 $\Psi(Q)$, 它仍是有限个实心闭多边形之并, 并取 $2mt$ 个共轭变换 $\widetilde{\Phi}_{c, j} = \Psi \circ \Phi_{c, j} \circ \Psi^{-1}$ ($c \in C$, $0 \leqslant j < m$). 对平面上任意两点 $z_1, z_2$, 因 $\Phi_{c, j}$ 保距, 有

$$
\big| \widetilde{\Phi}_{c, j}(z_1) - \widetilde{\Phi}_{c, j}(z_2) \big| = \lambda \big| \Phi_{c, j}(\Psi^{-1}(z_1)) - \Phi_{c, j}(\Psi^{-1}(z_2)) \big| = \lambda \big| \Psi^{-1}(z_1) - \Psi^{-1}(z_2) \big| = |z_1 - z_2|,
$$

故每个 $\widetilde{\Phi}_{c, j}$ 均为平面等距变换, 且 $2mt$ 份像 $\widetilde{\Phi}_{c, j}(\Psi(Q)) = \Psi(\Phi_{c, j}(Q))$ 内部两两不交, 并集恰好等于整个闭正 $6t$ 边形 $\mathcal{Q}$. 定理 1 证毕.
