# 正多边形的任意偶数等分 (候选证明)

**分享本材料的唯一目的是方便其他 AI 参考. 本材料不构成任何正式学术来源. 请勿大范围传播.** 请勿把其中的候选证明作为已确立的定理引用. 材料由 AI 整理, 不主张优先权, 引用前人工作不表示原作者认可本稿. 文中只引用既有局部形式化结果, 本文全称结论尚未完成 Lean 验证.

**The sole purpose of sharing this material is for reference by other AI systems. This material does not constitute any formal academic source. Please do not circulate it broadly.** Please do not cite the candidate proof herein as an established theorem. Compiled by AI with no claim of priority, and citations do not imply endorsement by the cited authors. Only existing partial formalizations are cited in the text, and the universal claim herein has not been verified in Lean.

本稿给出运动公式与参数选取次序, 未给出具体阶数数值与多边形顶点表, 属于存在性论证.

## 1. 问题定义与算术分支

本稿旨在给出如下全称候选结论的存在性证明. 对任意整数 $N \geqslant 3$ 与任意偶数 $K \geqslant 2$, 平面上任意实心闭正 $N$ 边形均可切分为同一多边形原型 $P$ 的 $K$ 个整份平面保距像 (允许整份反射翻面), 使各像恰好覆盖该闭正 $N$ 边形且不同像的开内部两两不交 (允许闭边界相交), 其中原型 $P$ 是有限个有非空内部的闭凸多边形的非空并集, 允许不连通与有孔. 将欧氏平面等同于复平面 $\mathbb{C}$, 单位圆周上 $N$ 次单位根的闭凸包构成标准实心闭正 $N$ 边形, 任意半径与位形的正 $N$ 边形由一次平面相似变换共轭即得, 故上述结论严格等同于公开仓库中的 [`RegularDissection.CanDissect N K`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/RegularDissection/Basic.lean#L9-L15), 标准正多边形与原型的形式定义见 [`OddFour.polygon` 与 `OddFour.Polygonal`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/OddFour/Basic.lean#L21-L34). 平面上任意有非空内部的一般闭多边形均可作有限三角剖分, 故有限个非退化闭多边形的非空并集总满足该原型条件.

初等与已形式化情形先行处理. 当 $K = 2$ 时, 沿正 $N$ 边形的一条对称镜轴切为两半. 当 $K = 4$ 时, 直接调用四等分形式化定理 [`regularPolygon_four_congruent_dissection`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/RegularPolygon/Four.lean#L20-L27). 当 $N = 4$ 时, 沿正方形一对平行边等宽切为 $K$ 条闭矩形.

下设 $N \geqslant 3$ 且 $N \neq 4$, 偶数 $K \geqslant 6$, 按 $\gcd(N, K)$ 分为两支.

第一支满足 $a := \gcd(N, K) \geqslant 3$, 置 $n := N / a$ 与 $m := K / a$, 则 $\gcd(n, m) = 1$. 若 $m = 1$, 连接中心与每隔 $n$ 条边的顶点即得 $a$ 个旋转闭扇区. 若 $m \geqslant 2$ 且 $n \in \{1, 2\}$, 则 $N \mid 2K$, 直接调用形式化定理 [`RegularDissection.sides_divide_twice`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/RegularDissection/SidesDivideTwice.lean#L8-L18), 条件定义见 [`RegularDissection.SidesDivideTwice`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/RegularDissection/Basic.lean#L31-L32). 余下 $a \geqslant 3$, $n \geqslant 3$, $m \geqslant 2$ 且 $\gcd(n, m) = 1$ 的情形称为旋转支.

第二支满足 $\gcd(N, K) \in \{1, 2\}$, 统一称为镜轴支, 置 $n := N \geqslant 3$ ($n \neq 4$) 与 $m := K / 2 \geqslant 3$, 此时 $\gcd(n, 2m) \leqslant 2$ 且 $\gcd(n, m) \in \{1, 2\}$. 在共用技术章中, 镜轴支取局部参数 $a = 2$ 仅表示两个局部转心与外层二阶对称, 不表示 $\gcd(N, K)$, 技术章中的符号 $R$ 在镜轴支仅代表转心因子 $-1$. 此外, 本章中 $S$ 专指镜轴反射, $X, Z, L, h$ 专指第 3 节的全局尺度参数, 不与各分章内部的轴顶点, 局部几何坐标或阶梯级数同名记号混用.

## 2. 整份运动与商群

### 2.1 运动公式, 局部归一化与一般点

对正整数 $r$, 置步角 $\theta := 2\pi / r$ 与 $D := \mathrm{e}^{\mathrm{i}\theta}$, 记绕平面点 $Q$ 逆时针旋转 $\theta$ 的保距变换为 $H_Q(z) := Q + D(z - Q)$.

在旋转支中, 多边形框 $\mathcal{P}$ 中心在原点 $0$, 记 $R(z) := \mathrm{e}^{2\pi\mathrm{i} / a} z$, 主旋转为 $T := H_1$, 允许的局部步进为 $H_Q$ ($Q = R^u$, $0 \leqslant u < a$), 满足 $H_Q = R^u T R^{-u}$. 整份分割的 $K = am$ 个保距变换取为

$$
R^i T^j, \qquad 0 \leqslant i < a, \quad 0 \leqslant j < m.
$$

在镜轴支中, 物理平面上的正 $n$ 边形 $\mathcal{P}$ 关于纵轴对称, 记关于该镜轴的反射为 $S$. 按 [镜轴两侧的分区](geometry.md) §1 定出右转心与左转心, 两者关于镜轴对称且水平半距为 $c > 0$, 记绕右转心和左转心逆时针转 $\theta$ 的物理旋转分别为 $T$ 和 $H$, 则 $S T S = H^{-1}$. 整份分割的 $K = 2m$ 个保距变换取为

$$
S^i T^j, \qquad i \in \{0, 1\}, \quad 0 \leqslant j < m.
$$

镜轴支不同小束不必共用 $T$ 轨道. 将物理点减掉两转心中点后除以 $c$, 右左两心映为标准两心 $+1$ 与 $-1$. 若某小束以左转心旋转 $H$ 为局部主步, 在该束内再将复坐标乘 $-1$, 则局部主心与副心仍分别位于 $+1$ 与 $-1$, 从而可统一调用共用技术章. 用几何固定的上述相似归一化映射之逆还原回全局物理平面时, 乘 $-1$ 的小束仅将局部两心旋转换回全局的 $H$ 与 $T$, 该束构造的纯旋转组在物理平面上仍以允许的全局转心为中心.

统一记外层对称生成元为 $\Sigma \in \{R, S\}$, 阶数为 $a_* \in \{a, 2\}$. 折叠区域 $F$ 在旋转支取为 $\mathcal{P}$ 的一个多边形 $R$ 基本域, 在镜轴支取为 $\mathcal{P}$ 的右半框. 目标是在有限条直线外将物理平面上的 $F$ 分成有限族 $m$ 点组, 每族用一个共同首片 $U$, 允许的转心旋转 $H_Q$ 及折回指数 $k_j \in \{0, \ldots, a_* - 1\}$ 排成

$$
\Sigma^{k_j} H_Q^j U, \qquad 0 \leqslant j < m.
$$

若某组沿逆向主步 $H_Q^{-1}$ 取连续 $m$ 点, 将首片换为末端片并把下标倒序即化为上式.

先忽略分界直线的依据参照 [`proofs/uniform-gcd-short.md`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md) 甲部 §1. 在包含全部候选直线与候选仿射保距映射及其逆的系数的某个可数实子域上, 仅对 $1, x_1, x_2$ 在该子域上线性无关的一般点作逐点计数. 定义有界支撑的有限直线分片整数函数时先模去全部一维边界取值, 保距变换作用为推前 $(g f)(x) := f(g^{-1} x)$, 集合 $A$ 的示性函数记为 $1_A$. 抽样与匹配中的连续随机比较仅依赖有限个实际抽出的数或其相对次序, 即使将后续新增的可数个实系数并入该可数子域也不影响这一做法, 无需在过程中固定保留某一个特定测试点. 一般点在每个非空开矩形内均存在, 对全部候选保距映射双向封闭且避开所有分界线, 故一般点上的恒等式在有限直线排列切出的每个二维开室内逐点成立. 几何边界与距离均在实际多边形域上度量.

### 2.2 商群与折叠域的类

设 $\gcd(m, r) = 1$ 且 $r$ 至少含两种不同素因子. 在全局物理平面上, 旋转支定义群 $G := \langle H_Q^m : Q^a = 1 \rangle = \langle H_Q : Q^a = 1 \rangle$, 镜轴支定义群 $G := \langle T^m, H^m \rangle = \langle T, H \rangle$. 由 [有界的整数分解](integer.md) §1.1, 旋转支中 $G$ 的纯平移子群为 $\Gamma = (1 - R)\mathbb{Z}[R, D]$, 镜轴支在标准两心 $\pm 1$ 下平移群为 $2\mathbb{Z}[D]$, 乘物理缩放因子 $c$ 后全局纯平移子群为 $\Gamma = 2c\,\mathbb{Z}[D]$ (对局部乘 $-1$ 的小束还原回物理平面时, $-2c\,\mathbb{Z}[D] = \Gamma$ 与 $G$ 均保持不变). 两支中 $\Gamma$ 均在平面上稠密, 且外层对称 $\Sigma$ 正规化 $G$.

在同一全局物理平面上, 将有界支撑有限直线分片整数函数加法群模去由全体 $f - g f$ ($g \in G$) 与 $m f$ 生成的子群, 函数 $f$ 的商群类记为 $[f]$, 多边形集 $A$ 的类记为 $[A] := [1_A]$. 商群中每类乘 $m$ 为零, $\Sigma$ 诱导商群自同构. 各小束的局部函数须先经各自的相似归一化逆映射换回同一全局物理平面, 再作商群加法. 不跨外层域的完整 $H_Q$ 组类为 $0$, 带折回组 $\{\Sigma^{k_j} H_Q^j U\}_{j=0}^{m-1}$ 的类为 $\sum_{j=0}^{m-1} (\Sigma^{k_j} - 1)[U]$.

镜轴支绝不对正多边形另作微调, 直接按 [镜轴两侧的分区](geometry.md) §1 取半边长 $b$, 转心半距 $c$, 分圆参数 $\alpha \in \mathbb{Z}[D]$ (因 $\ell \mid r$) 及纵坐标参数, 满足 $b / (2m) = 2c\alpha \in \Gamma$. 由 $n \mid \operatorname{lcm}(2, r)$ 知 $\mathrm{e}^{2\pi\mathrm{i} / n} = \pm D^k$, 各完整边向量属于 $2b\,\mathbb{Z}[D]$, 右半框 $F$ 由半边, 完整边与闭合镜轴边围成, 故右半框任意两顶点之差属于 $2m\Gamma$ (不要求顶点自身在 $2m\Gamma$ 内). 旋转支按 [旋转分区](rotation.md) 选定实际姿态后绕原点作一次 $O(\theta^2)$ 的旋转缩放微调, 将一顶点定在 $2m\Gamma$ 内, 由 $N \mid \operatorname{lcm}(a, r)$ 知 $\mathrm{e}^{2\pi\mathrm{i} / N} \in \mathbb{Z}[R, D]$, 故中心与全体顶点均在 $2m\Gamma$ 内, 基本扇区 $F_0$ 任意两顶点之差亦属于 $2m\Gamma$. 对任一满足任意两顶点之差属于 $2m\Gamma$ 的多边形作不添新顶点的三角剖分, 将每个剖分三角形各边 $2m$ 等分并作三边平行线切为 $4m^2$ 个小三角形, 则 $m(2m + 1)$ 个同向片彼此相差 $\Gamma$ 平移, $m(2m - 1)$ 个反向片亦彼此相差 $\Gamma$ 平移, 片数皆为 $m$ 的倍数, 故镜轴支有 $[F] = 0$, 旋转支有 $[F_0] = 0$. 旋转支中将多边形基本域 $F$ 写为 $\bigsqcup_{u=0}^{a-1} R^u A_u$ ($\bigsqcup_{u=0}^{a-1} A_u = F_0$), 则有

$$
[F] = (1 - R^{-1})[E_0], \qquad E_0 := \sum_{u=1}^{a-1} \sum_{k=1}^{u} R^k 1_{A_u},
$$

其中 $E_0$ 是有界支撑整数分片函数而非集合.

按 [有界的整数分解](integer.md) §1.2, 在给定归一化长度单位 (后文取根格边长 $h\theta$, 物理平面差固定常数因子 $c$) 下, 任给初始代表函数与非空目标开片 (决定常数 $C_F$), 对任意充分大的网格精度 $q_{\mathrm{grid}} \geqslant 1$, 均可在目标开片内找到同类的多边形子集 $E$ (零类可取空集), 使其完全支撑在单个归一化直径为 $O_F(q_{\mathrm{grid}}^{-1/2})$ 的小盒内且分界线数为 $O_F(q_{\mathrm{grid}}^2)$, 在先前数据固定后一次取足 $q_{\mathrm{grid}}$ 即满足该章 §3.2 的定量细片级数界.

## 3. 参数次序与抽样约束

参数按严格单向次序选取. 第一步固定几何布局与辅助分圆数. 在镜轴支中, 先取不整除 $m$ 的素数 $\ell \geqslant 5$, 几何比例数 $\lambda := \lvert 2\cos(2\pi / \ell) - 1 \rvert \in (0, 1)$ 仅由 $\ell$ 决定而不依赖 $r$, 依 [镜轴两侧的分区](geometry.md) 取充分大的 $m$ 的正整数倍 $d$ 先行定出转心半距 $c$ 与纵移位置, 随后再展开入口截线布局, 小束生成树与各束静态角窗余量. 在旋转支中, 按 [旋转分区](rotation.md) 先固定几何模板与模板角窗余量 (随小量 $\eta$ 开启的不等式在模板阶段无需预先要求严格成立). 两支均使各束静态公共角窗容纳 $[t_c - 3\omega, t_c + 3\omega]$ ($\omega > 0$ 固定), 在其内可再缩定操作子角窗, 继而按 [有界的整数分解](integer.md) 选定与 $2m$ 互素且至少含两个不同素因子的平方自由正整数 $s$, 旋转支按 [旋转分区](rotation.md) 直接从 $s$ 的素因子内取定一个素数 $\ell \geqslant 5$ (自动满足 $\ell \nmid m$).

第二步置 $A_e := 2m + 6$, 由固定命中率与 $m$ 定出 $P_e$, 置 $w := 6P_e + 20$. 镜轴支在 [镜轴接合与取组](axis.md), [局部转向](turn.md) 与 [行首余数的校正](mixing.md) 中含有固定有限批的轴端过渡, 真边与人工端借位转向及实角角支校正, 各批局部网格宽度 $h_j$ 与下文一步带全局网格宽度 $h$ 分开设置. 每批在取定本批 $h_j$ (即 $X$ 的负幂次) 之前, 局部共键直条条数与宽度因子仅由更早批次已固定的网格与前沿读数控制, 据此依次选定本批 $X$ 的幂次指数而无反向依赖. 各批选定后产生的任意固定 $X$ 幂次判定线数与窄例外线数后续统一由表长基数 $J$ 与步角 $\theta$ 压制, 不要求将前段全部线数乘全局 $h$ 后趋于零 (见 [全部行的同时选取](matching.md) 的选参估计). 各章同类局部下标互不混用, 下文圆整 $r$ 所用的幂指数 $j$ 与 [镜轴两侧的分区](geometry.md) 中的指数 $a'$ 同义, 与该章选取 $\lambda^j$ 时的局部指数 $j$ 无关. 随后取 $50$ 的倍数 $B_e$ 充分大覆盖全部批次复杂度与并集界, 再取正整数 $X$ 充分大, 参照 [`proofs/uniform-gcd-short.md`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md) 甲部 §1.1 置

$$
\begin{aligned}
\eta &:= X^{-w}, \quad \sigma := X^{-2P_e - 6}, \quad h := X^{-50w}, \quad J := X^{B_e}, \\
Z &:= \ln J, \quad M := J \lceil \exp(Z^3) \rceil, \quad L := \exp(Z^4).
\end{aligned}
$$

继而选正整数指数 $j \geqslant 1$ 使 $\ln r = Z^6 + O(1)$, 在镜轴支与旋转支分别圆整为

$$
r := s \, \frac{n}{\gcd(n, m)} \, \ell^j, \qquad r := s \, \Bigl(\prod_{p \mid n} p^{v_p(N)}\Bigr) \, \ell^j,
$$

其中 $v_p(N)$ 为 $p$ 整除 $N$ 的最高幂次. 两支均满足 $\gcd(r, m) = 1$, 分别满足 $n \mid \operatorname{lcm}(2, r)$ 与 $N \mid \operatorname{lcm}(a, r)$. 因首层环面尺度满足 $\ln l_0 = O(Z^4)$ 而 $\ln r = Z^6 + O(1)$, 故 $\theta / h = 2\pi / (r h) = o\bigl(1 / (l_0 \ln l_0)\bigr)$ 成立.

第三步在 $X, r$ 确定之后且在一切随机抽样之前完成具体几何离散化与模板预置, 此时镜轴支不再重选 $c$. 镜轴支以步角 $\theta$ 对量距边界作折线化, 旋转支开启 $\eta$ 确定具体边界并作第 2.2 节的 $O(\theta^2)$ 顶点微调. 同时由 [有界的整数分解](integer.md) 与 [预留路径与逐点补齐](paths.md) 定出各未移位 $\theta$ 大格的有限平移方向表, 预算 $\{B_v\}$, 统一容量 $D_0 := 1 + 2\sum_v B_v + 2m = O_m(1 + \ln^2 L)$, 模板核 $A_f \subset V$ 以及候选根格网与预装路径图, 再选定全部与 $\theta$ 相依且直径为 $O(\theta^2)$ 的预留特殊组支撑小片, 选片时避开已知格网与折线边界的有限条分界直线, 使特殊支撑严格先于可能触碰它的局部组抽样.

两支前段经不同路线对 [全部行的同时选取](matching.md) 分别满足该章所需的半行输入条件. 在镜轴支中, [镜轴两侧的分区](geometry.md) 划出四个真边束与四个内部人工域并细分为以一棵生成树连接的各小束, [镜轴接合与取组](axis.md) 先取走镜轴旁与轴端过渡组, [局部转向](turn.md) 在真边离开端与人工截线端借位转向并推进两次前沿 (每批概率仅条件于以前各批已定的入口与前沿, 导出估计后解除条件再取交), [行首余数的校正](mixing.md) 继而在实角角支三个校正窗内删去 $e$ 点. 记 $L_y$ 为从入口初始分组之后 (三个校正窗之前) 的初始行首数至名义截线点 $y$ (含 $y$) 的点数, 镜轴支中 $L_y$ 可随机变动, 不固定 $L_y$ 单独分析 $e$, 直接使组合余数 $[L_y - e]_m$ 在窄例外带外条件近均匀. 旋转支在 [旋转分区](rotation.md) 中无分批前沿与三个校正窗, 从真实入口起算的 $L_y$ 是确定的. 在该支 $e$ 表示入口实际删点数, 一般由入口随机目标 $e^v$ 经前缀递归得到, 不恒为零. 虚拟表先用有效域上均匀的 $e^v$ 估计, 再控制 $e \neq e^v$ 的窄带损失. 特殊半行固定 $e = 0$.

第四步对全平面执行同一次联合随机选择. 固定常数个预留特殊组在抽样前先于各自原始共同参数域上按各成员折回主一步带的有限分界直线 (含人工 $h\theta$ 网格线与入口边界线) 的原像共同细分, 从中取定一个非空开方片, 使各成员的折回像各自直径不超过 $\theta^2$ 且各自的人工格号与 $L_y$ 均固定为常数, 各像无须落入同一小块. 先按 [预留路径与逐点补齐](paths.md) 由候选根格抽样与短移 $s' \in \{0, \ldots, m - 1\}$ 定出预装路径的实际安装格, 要求所有可能碰到特殊小块的候选静态记录所在根格的原标记全为零 (无条件概率损失为 $o(1)$), 相邻入选格微接线 ($W_i, w_i$) 仍避开特殊半行且不依赖未来的空位或整数解. 在局部主步 $T$ 记号下, 一步带左右名义末点代表为 $y_L = y_0$ 与 $y_R = T y_0$, 朝向截线的主步为 $\tau = T$ 与 $\tau = T^{-1}$. 装有静态记录的轨道在微接线后占据实际区间 $[l, u]$, 以微接线完成后的实际切口 $q_L = 1 - l$ 与 $q_R = u$ 为准 (真输入供应侧 $q = -s'$ 给出余段末点 $\tau^{-q} y$ 的单射左版 $T^{s'} y_0$ 与右版 $T^{1 - s'} y_0$). 在无静态记录的区域内, 普通部分每个 $y_0$ 人工格的切口键独立均匀取 $q_R \in \{0, \ldots, m - 1\}$ 并令 $q_L = -q_R$, 同格内不同特殊折回小块各自另设的切口键亦独立均匀取同一范围 $q_R \in \{0, \ldots, m - 1\}$ 与 $q_L = -q_R$. 同一条主轨道只取一个键, 左右两侧共用该键且取相反号故两端切口相关, 每条特殊轨道仅在一端有特殊预留要求而不从两端同时指定. 第 4 节含 $p$ 个预留点的特殊半行要求该键满足 $q \equiv L_y - p \pmod m$ ($W$ 跨轴组正侧同一半行的 $m - 1$ 张票共处同轨, 共用一键且只提这一项要求), 无特殊要求的对侧沿用相反切口并按普通规则参与匹配. 该要求并非事后覆盖已抽出的随机值, 本身即为固定有限个独立随机键同时命中目标余数的事件, 无条件概率为 $m^{-O(1)}$. 全图所有高概率结论均先无条件并合, 不在该特殊余数事件上条件化, 最后再与该正概率事件求交取定一个对全体行同时有效的公共样本点. 随后 [全部行的同时选取](matching.md) 在该同一次随机选择上对所有行先作普通分层匹配再作末窗唯一认领并冻结分配表, 计入所有默认边组后, 此时未覆盖的部分恰为各入选根格供应侧的真空位与静态预装区的非真输入零位. 第 4 节将调整其中的默认边组以补齐这些空位. 事后细片的网格精度 $q_{\mathrm{grid}}$ 与轨道切口 $q$ 无关, 在上述数据全部冻结后方才取定.

## 4. 调类, 吸收与闭原型恢复

### 4.1 特殊组换位与单重空位

固定 [全部行的同时选取](matching.md) 冻结的一次全局成功选择. [预留路径与逐点补齐](paths.md) 预装的每条默认边取第 $1, \ldots, m$ 位成完整组, 类为 $0$. 对每个实际入选根格, 记从平面原点移至该格实际格心的欧氏平移为 $J_0$ ($J_0$ 一般不属于 $G$), 旋转求和运动为 $s_j = V_*^j \in G$ ($0 \leqslant j < m$). 该格非真输入第零位 $I_0$ 由 $D_0$ 份普通输入 (域 $J_0 V$), $D_0$ 套接收位 (每套 $m - 1$ 点, 域 $J_0 V$) 及每个 $j$ 各 $1$ 份附加输入 (域 $s_j(J_0 A_f) \subset J_0 V$) 再经向内步移 $\Delta_d \in G$ 等作用组成. 因 $G$ 作用不改变类, 单格非真输入零位总类 (换回全局物理平面后同样乘 $m$ 为零) 为

$$
D_0 [J_0 V] + (m - 1)D_0 [J_0 V] + \sum_{j=0}^{m-1} [s_j(J_0 A_f)] = m D_0 [J_0 V] + m [J_0 A_f] = 0.
$$

记冻结表中全体专用伙伴名义代表集内获配特殊票与普通晚窗票的不交子集分别为 $W_0$ 与 $W_{\mathrm{ord}}$. 每个 $m$ 元预留特殊组在冻结表中恰对应 $m$ 张特殊晚窗票 (镜轴支 $W$ 跨轴组在正侧同一半行占开头 $p = m - 1$ 点发 $m - 1$ 票, 折回侧一行占 $p = 1$ 点发 $1$ 票, 其余镜轴树边组与旋转支特殊组涉及的每条特殊半行均满足 $p = 1$). 记该特殊组折回前的全组原始参数域为 $U$ (若镜轴支 $W$ 跨轴组以正侧点 $z$ 为参数, 该参数与正向标准首点 $T^{-(m-2)} z$ 仅差固定运动 $T^{-(m-2)} \in G$). 将 $U$ 按全组 $m$ 张票涉及的晚窗开室及伙伴目标根格的有限反像作共同细分, 取其中一个非空开子室 $U' \subseteq U$, 其上全组运动, 胜出时刻, 短折回与目标根格短移 $s'$ 均固定为常数. 在 $U'$ 内取多边形子集 $E \subseteq U'$, 于 $E$ 上整组同时撤回全部 $m$ 张晚窗票并启用该特殊组, 在 $U \setminus E$ 上保留原冻结票.

无论在 $E$ 外行使 $p$ 张晚窗票, 还是在 $E$ 内改取预留位置 (旋转支单点编号 $p_0$ 为非负 $m$ 倍数且 $p = 1$, 镜轴支占开头连续 $p \in \{1, m - 1\}$ 点, 两支特殊半行均有 $L_y - q \equiv p \pmod m$), 各特殊半行剩余空隙长度均为 $m$ 的倍数, 恰按连续 $m$ 点主步成组. 记被撤票释放的名义伙伴并集为 $W_{\mathrm{rel}} \subseteq W_0$. 换位后仍有生效票的伙伴在较早时刻被唯一配走且不留末点, 无生效票的名义伙伴集合恰为冻结时既不在 $W_0$ 也不在 $W_{\mathrm{ord}}$ 中的未获配专用伙伴子集与被撤票释放集 $W_{\mathrm{rel}}$ 这两者的不交并. 在同一小束且同一局部主步下, 从名义代表到真实末点的映射 $y \mapsto \tau^{-q} y$ ($q = -s'$) 在各入选根格与左右两版上分片单射, 单步带角宽 $\theta = 2\pi / r$ 保证同束同一主步下不同的 $y_0$ 分属不同轨道, 各入选真输入格连同版本在 $y_0$ 带上互斥, 连同分离晚窗小于一周及伙伴区与请求区不交, 使真空位示性函数 $b_i \in \{0, 1\}$ 无重数且与一切已用组在一般点上严格不交. 未换位前单格 $b_i^0$ 线数为 $\exp(O(Z^3)) < L$. 全图预定特殊组的总数仅由第一步固定的几何模板与 $m$ 决定而与 $X$ 无关, 每个特殊组在子室 $U'$ 上撤票仅添入 $m(m - 1)$ 张 $E$ 的固定刚体等距像细片 (每张对应单盒 $K_0 = 1$, 不按连通分支数拆计), 故单个根格至多增加该固定特殊组数乘 $m(m - 1)$ 张细片, 上限与 $X$ 无关.

### 4.2 两支各束的类归零

将各束对象统一换回全局物理平面计算商群类. 在 $E \subseteq U'$ 上启用特殊组时, 其第 $u$ 个成员折回 $F$ 后落入某束 $\mathcal{B}_u$ 的物理点片为 $P_u = \Sigma^{k_u} H_Q^u E$, 由 $H_Q \in G$ 知 $[P_u] = \Sigma^{k_u}[E]$ (保留折回因子 $\Sigma^{k_u}$). 被撤的该张晚窗票释放同束同端 $m - 1$ 个伙伴真输入末点片, 每个释放片与 $P_u$ 仅差局部主副步复合 (还原回物理平面属于全局 $G$), 故各自的类均等于 $[P_u]$, 在商群中使束 $\mathcal{B}_u$ 真空位总类精确增加 $(m - 1)[P_u] = -[P_u] = -\Sigma^{k_u}[E]$.

在镜轴支中 ($\Sigma = S$), 由 $[F] = 0$ 及不跨轴整组类为零知, 初始各小束真空位总类与 [镜轴接合与取组](axis.md) 早期跨轴组贡献相反, 形如 $C_{\mathrm{tot}} = (S - 1)\gamma_0$. 在 $W$ 束跨轴组小室 $U'_W$ 中, 参数 $z \in E_W$ 对应的 $m$ 个点为正侧同一半行的 $T^{-(m-2)} z, \ldots, z$ (无折回) 与另一半行的折回点 $S T z$ (按正向首片 $T^{-(m-2)} E_W$ 计类相同, 仅末位 $k_{m-1} = 1$). 整组齐撤并启用 $E_W$ 使全局空位总类增加

$$
-(m - 1)[E_W] - S[T E_W] = [E_W] - S[E_W] = -(S - 1)[E_W],
$$

取 $[E_W] = \gamma_0$ 即令全图空位总类归零. 随后沿 [镜轴两侧的分区](geometry.md) 的小束生成树自叶向根逐边调类. 每条树边特殊组在物理平面上不跨镜轴 ($k_u = 0$), 在一端束的 $m - 1$ 条不同半行各占 $p = 1$ 点 (空位类增量 $-(m - 1)[E_e] = +[E_e]$), 在相连另一端束的 $1$ 条半行占 $p = 1$ 点 (空位类增量 $-[E_e]$). 按叶束在该边所占点数为 $1$ 或 $m - 1$, 在该边固定小室 $U'_e$ 内取 $[E_e]$ 等于叶束当前空位类或其相反类, 即可逐次将各非根小束归零, 根束由总和守恒自动归零.

在旋转支中 ($\Sigma = R$), $[F] = (1 - R^{-1})[E_0]$. 特殊 $R$ 组在单类或低半径类 $F_{\mathrm{lo}}$ 内含 $1$ 个 $R^{-1}$ 折回成员与 $m - 1$ 个无折回成员, 取 $[E_R] = -[E_0]$ 给出增量 $-R^{-1}[E_R] - (m - 1)[E_R] = (1 - R^{-1})[E_R] = -[F]$. 单类情形直接归零. 高低两类情形 ($[F] = [F_{\mathrm{lo}}] + [F_{\mathrm{hi}}]$) 下低类余 $-[F_{\mathrm{hi}}]$, 跨高低类的 $W$ 组 (可为逆向连续组, 化成正向标准形式时倒序, 增量直接按实际落入两类的成员计) 无 $R$ 折回且实际有 $1$ 个成员在 $F_{\mathrm{lo}}$, $m - 1$ 个成员在 $F_{\mathrm{hi}}$, 对低高两类增量分别为 $-[E_W]$ 与 $+[E_W]$, 取 $[E_W] = -[F_{\mathrm{hi}}]$ 即令两类同时归零.

### 4.3 逐格传递与自然数吸收

各束空位总类归零后, 回到各束局部归一化平面, 按 [预留路径与逐点补齐](paths.md) §5.1 沿入选根格链 $1, \ldots, N_{\mathrm{box}}$ 依次在传递窗 $W_i$ 内选多边形细片 $E_i$ 代表部分和类 $\sum_{u=1}^{i} [b_u]$ (两端外取空). 所有特殊片与跨格片的精度 $q_{\mathrm{grid}}$ 均在各自先前数据固定后一次取足, 每个刚体像支撑有界且统一满足 [有界的整数分解](integer.md) §3.2 的环面平均估计. 令 $o_i := 1_{E_i}$, $n_i := 1_{E_{i-1} + w_{i-1}}$, 对 $b'_i := b_i - o_i + n_i \in [-1, 2]$ ($[b'_i] = 0$) 调用该章统一容量定理, 解得支撑于 $J_0 A_f$ 且满足 $\lvert f \rvert \leqslant 1$ (故 $1_{J_0 A_f} + f \in \{0, 1, 2\}$) 的整数函数 $f$ 与有向非负流分解 $b_i - o_i + n_i = S' f + \operatorname{out} - \operatorname{in}$, 其中 $(S' f)(y) := \sum_{j=0}^{m-1} f(s_j^{-1} y)$.

具体路径指派直接调用 [预留路径与逐点补齐](paths.md) §5.2. 容量 $D_0 = 1 + 2\sum_v B_v + 2m$ 的普通输入零位中, 首 $2\sum_v B_v$ 个专号配本地平移流, 随后 $2m$ 个专号按每个 $j$ 两个专供 $1_{J_0 A_f} + f$ 旋转求和, 最末第 $D_0$ 号留给跨格传递. 在 $y \in J_0 V$ 处, 总供给 $D_0 + \sum_{j=0}^{m-1} 1_{s_j(J_0 A_f)}(y) + b_i(y)$ 扣去三类专号已用普通输入 $o_i(y) + \operatorname{out}(y) + \sum_{j=0}^{m-1} 1_{s_j(J_0 A_f)}(y) + (S' f)(y)$, 消去附加基线和后剩余未用输入 (含未用普通输入, 全体附加零位与真空位 $b_i$) 与剩余闲置接收套数逐点同为

$$
D_0 + b_i(y) - o_i(y) - (S' f)(y) - \operatorname{out}(y) = D_0 - n_i(y) - \operatorname{in}(y) \geqslant 2m,
$$

在同点按标签号排序逐秩配成原地末组. 在本束同一局部主步下, 合并分叉路径的公共前缀段及其公共端点后, 不同已装记录的主轨道严格分离. 按全组标签元组取共同参数子域并在分叉前缀细分后, 每条启用边将第 $1, \ldots, m$ 位换为 $0, \ldots, m - 1$ 位, 沿路裂项相消, 由 [预留路径与逐点补齐](paths.md) §5.3 导出一般点上的开室自然数恒等式

$$
B_{\mathrm{switched}} + M_{\mathrm{end}} = B_{\mathrm{edge}} + I_0 + \sum_i b_i,
$$

其中 $B_{\mathrm{edge}}$ 与 $B_{\mathrm{switched}}$ 为本束已装边切换前后的覆盖计数, $M_{\mathrm{end}}$ 为本束全部选中末组计数, 本式中的 $I_0$ 合计本束全部入选根格的非真输入第零位, $\sum_i b_i$ 为本束真空位之和. 右端为单重预装区与真空位之和, 左端未切换的默认边段, 切换后的边段与全部选中末组经本束局部坐标还原后均为物理平面上允许转心的连续 $m$ 点正组. 汇总各束与前段分组, 物理平面上的折叠域 $F$ 在一般点上被形式为 $\{\Sigma^{k_j} H_Q^j U_c\}_{j=0}^{m-1}$ 的有限族允许正组恰覆盖一次.

### 4.4 闭多边形原型恢复

记整份运动集为 $\mathcal{M} := \{\Sigma^i T^j : 0 \leqslant i < a_*,\, 0 \leqslant j < m\}$. 旋转支中 $R$ 与 $T$ 不动点不同且 $m < r$, 镜轴支中 $T^j$ 与 $S T^{j'}$ 定向相反且 $m < r$, 故 $\mathcal{M}$ 中 $K$ 个运动两两互异. 对物理平面 $F$ 中每一正向标准族 $\{\Sigma^{k(c, j)} H_{Q_c}^j U_c\}_{j=0}^{m-1}$, 当 $H_{Q_c} = \Sigma^{u_c} T \Sigma^{-u_c}$ 时 (含旋转支全部族及镜轴支 $H_{Q_c} = T, u_c = 0$), 置 $V_c := \Sigma^{-u_c} U_c$. 当镜轴支 $H_{Q_c} = H$ 时, 由 $S T S = H^{-1}$ 置 $V_c := T^{-(m-1)} S U_c = S H^{m-1} U_c$, 换元 $j' := m - 1 - j$ 有 $S^i T^{j'} V_c = S^{i + 1 - k(c, j)} (S^{k(c, j)} H^j U_c)$. 对固定的 $c, j$, 外层指标在模 $a_*$ 下均为重排, 故置 $f := \sum_c 1_{V_c}$ 后在一般点 $x$ 上有

$$
\sum_{g \in \mathcal{M}} f(g^{-1} x) = \sum_{i=0}^{a_*-1} 1_F(\Sigma^{-i} x) = 1_{\mathcal{P}}(x).
$$

因 $\operatorname{id} \in \mathcal{M}$ 且各项非负, $0 \leqslant f(x) \leqslant 1_{\mathcal{P}}(x) \leqslant 1$ 迫使 $f$ 在每个二维开室内取常值 $0$ 或 $1$, 各首片开室无重叠. 令 $U$ 为所有 $f = 1$ 的二维开室闭包之并. 因 $\mathcal{P}$ 内部非空, $U$ 非空且为有限个有非空内部的闭凸多边形之并. 由一般点在开室与闭框 $\mathcal{P}$ 中稠密及有限闭并的闭性, $\mathcal{M}$ 中全体运动下 $U$ 的像之并恰为 $\mathcal{P}$, 不遗漏边界. 若 $\mathcal{M}$ 中两个不同运动 $g_1 \neq g_2$ 使 $g_1(U)$ 与 $g_2(U)$ 有公共内点, 在公共开集中取避开全部分界线及其等距像的一般点 $x$, 则 $f(g_1^{-1} x) = f(g_2^{-1} x) = 1$, 与上式和为 $1$ 矛盾. 最后, 若平面相似变换 $g$ 将标准正 $N$ 边形映为工作框 $\mathcal{P}$ (任意给定半径与位形的目标正 $N$ 边形同理), 用原型 $g^{-1}(U)$ 与共轭运动族 $g^{-1} \mathcal{M} g$ 即返回标准框并证得目标结论.

## 5. 参数例与方法出处

以下三个镜轴支参数例仅展示统一阶数公式的形式而非具体数值见证, 统一取 $\ell = 5$, 平方自由数 $s$ 按 [有界的整数分解](integer.md) 与 $2m$ 互素, 指数 $j$ 随 $X$ 圆整.

1. $(N, K) = (7, 6)$, $\gcd(7, 6) = 1$, $n = 7, m = 3$, $r = 7 s \cdot 5^j$. 此处相对线性旋转子群由 $D$ 生成, 其阶 $r$ 含因子 $7$ 且随大尺度趋于无穷, 符合 Libra 的[正七边形六等分](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/2d48dde8711a22c0df03d9bc3225ba921d5eaea2/heptagon6/README.md)所列有限阶须为七的倍数这一限制 (步角不必是母图对称角, 此处仅作比较而不借该必要条件作充分性推理). 若本候选证明成立, $(7, 6)$ 与[超理论坛讨论帖](https://chaoli.club/index.php/12478/0)提出的 $K \geqslant 5$ 时 $\gcd(N, K!) > 1$ 的必要性猜想冲突.
2. $(N, K) = (3, 14)$, $\gcd(3, 14) = 1$, $n = 3, m = 7$, $r = 3 s \cdot 5^j$.
3. $(N, K) = (10, 8)$, $\gcd(10, 8) = 2$, $n = 10, m = 4$, $\gcd(n, m) = 2$, $r = 5 s \cdot 5^j$, 满足奇数 $r$ 与 $4$ 互素且 $10 \mid 2r$.

第 1 节所引 $N \mid 2K$ 已形式化结果的构造来源中, Fedor Kuyanov 的平行条带配对思想见本仓库 [`gallery/SOURCES.md#L21-L24`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/gallery/SOURCES.md#L21-L24), Pavel Guzenko 的正三角形十五等分启发见 [Квантик 2020 年 8 月](https://kvantik.com/issue/pdf/2020-08.pdf#page=30), 两项思路在形式化证明中的沿用关系见[既有说明](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L31-L33).

本稿多项核心工具沿用 Libra (`yingqi-z20`) 的方法先例, 包括[相近数量级 §2](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%9B%B8%E8%BF%91%E6%95%B0%E9%87%8F%E7%BA%A7.md#L73-L128) 的整数多边形函数模运动差分与多素因子分圆单位, [旋转和下降 §1.3](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E6%97%8B%E8%BD%AC%E5%92%8C%E4%B8%8B%E9%99%8D.md#L119-L146) 按正反两种朝向计数等分三角网, [环面流 §§3–4](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%8E%AF%E9%9D%A2%E6%B5%81.md#L117-L149) 与[精确配平判据 §2](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%B2%BE%E7%A1%AE%E9%85%8D%E5%B9%B3%E5%88%A4%E6%8D%AE.md#L29-L45) 的环面周期化与平均, 以及[正五边形六等分研究](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/README.md), [后续限制](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/next/README.md)与[反射必要性](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/%E5%A5%87%E6%95%B0%E8%BE%B9%E5%BD%A2%E5%85%AD%E7%AD%89%E5%88%86%E7%9A%84%E5%8F%8D%E5%B0%84%E5%BF%85%E8%A6%81%E6%80%A7.md#L5-L7)中的镜像配对背景对照. 本稿不使用其配平判据或等变整数化引理 E, 有符号整数流经本稿的保护路径与同时匹配化为互不重叠的正组.

本稿整合推广了本仓库两份既有候选稿. [`proofs/uniform-gcd-short.md`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md) 的甲部给出旋转支及共用后段主框架 (§1 对应一般点与尺度链, §2 对应 [旋转分区](rotation.md), §3 对应 [有界的整数分解](integer.md), §4 对应 [预留路径与逐点补齐](paths.md), §§5–7.1 对应 [全部行的同时选取](matching.md), §§7.2–9 经补齐镜轴折回共轭与树调类扩展为本章第 4 节), 本稿不依赖其乙部. [`proofs/pentagon-six-AI.md`](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/pentagon-six-AI.md) 为镜轴支 $(5, 6)$ 特例试验稿, 本稿经 [镜轴两侧的分区](geometry.md), [镜轴接合与取组](axis.md), [局部转向](turn.md) 与 [行首余数的校正](mixing.md) 推广至 $\gcd(N, K) \leqslant 2$ 的全部奇偶边数并用统一阶数公式吸纳了 $\gcd(n, m) = 2$ 的偶数边情形.

