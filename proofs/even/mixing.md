# 行首余数的校正

## 1. 抬起角坐标与局部输入条件

### 1.1 抬起角坐标与余数势函数

在镜轴分支中固定整数 $m \geqslant 3$. 取 [镜轴两侧的分区](geometry.md) 给出的任一小束两端中的一端, 平移复平面 $\mathbb{C}$ 使该束的主转心位于原点 $0$, 另一转心位于 $Q_0 \neq 0$. 实际分片只由有限条直线及其等距像划分平面后再取二维开室的闭包决定, 故全章略去有限条分界线而只论一般点.

记本端沿行向内的主步为 $\tau z := \exp(\mathrm{i} e \theta) z$, 其中定向符号 $e \in \{1, -1\}$, 步角 $\theta = 2\pi / r > 0$, 正整数 $r$ 满足 $(m, r) = 1$, 全部几何参数均直接取自 [镜轴两侧的分区](geometry.md). 在本端同一连续角支上任取一条共同截线角 $\beta \in \mathbb{R}$, 对本端所涉各点统一使用抬起到实数的有向角坐标 $e(\arg z - \beta) \in \mathbb{R}$. 主步 $\tau$ 在此抬起坐标上精确加上 $\theta$ 而不取模 $2\pi$, 任意幂次 $\tau^\nu$ ($\nu \in \mathbb{Z}$) 均沿此抬起坐标加 $\nu\theta$. 沿用 [镜轴两侧的分区](geometry.md) 的正 $r$ 边形量距 $\rho(z)$, 即点 $z$ 在固定起始相位且夹角依次相差 $\theta$ 的 $r$ 个单位向量上的最大投影. 该量距恒满足 $\rho(\tau z) = \rho(z)$ 与 $|\rho(z_1) - \rho(z_2)| \leqslant |z_1 - z_2|$, 且对一切 $z \neq 0$ 成立 $\cos(\theta / 2) \leqslant \rho(z)/|z| \leqslant 1$, 故在有界集上有 $0 \leqslant |z| - \rho(z) \leqslant \theta^2 |z| / 8 = O(\theta^2)$, 在离原点有正距离处的任意半径 $C\theta$ 圆盘内每个水平集 $\rho(z) = c$ 仅由 $O_C(1)$ 条直线段组成.

用 [镜轴两侧的分区](geometry.md) 给出的束径向界 $0 < a < b$, 在抬起角坐标中定义代表带

$$
F := \{z \mid 0 < e(\arg z - \beta) < m\theta, \quad a < \rho(z) < b\}.
$$

满足 $a < \rho(z) < b$ 的每条主行在抬起坐标中每隔 $\theta$ 有一点, 故在 $F$ 内恰有 $m$ 个代表. 从每条行在本端当前可继续分组连续段的起点起沿 $\tau$ 依次编号为 $0, 1, 2, \dots$. 辅助步每次从行上取点时, 行首至首次取点之前及同一行相邻两次取点之间都须留下 $m$ 的倍数个未用点以按 $\tau$ 分为连续 $m$ 点组, 故先前取走 $j$ 点后下一点可取当且仅当其抬起角严格在前次之后且编号模 $m$ 为 $j$, 该条件等价于沿抬起角坐标作 $\tau^m$ 折回后落在 $F$ 内的唯一可取代表处.

本章一切延长带均只在抬起角坐标中向 $F$ 两侧各延伸固定倍数的 $\theta$ 且保持 $a < \rho(z) < b$, 当 $\theta$ 充分小时总角宽远小于 $2\pi$, 无任何绕周重合. 对支于该抬起延长带上的函数 $g$, 定义折回算子

$$
(\Pi g)(y) := \sum_{\nu \in \mathbb{Z}} g(\tau^{m\nu} y), \qquad y \in F,
$$

其中 $\tau^{m\nu} y$ 的抬起角为 $e(\arg y - \beta) + m\nu\theta$, 仅当该角落在 $g$ 的固定倍 $\theta$ 抬起支撑内且无绕周时才有非零项, 求和实际只有有界多项. 记 $\mathcal{T}$ 为 $F$ 内走一步 $\tau$ 再沿抬起角折回 $F$ 的映射, 即当 $0 < e(\arg y - \beta) < (m - 1)\theta$ 时 $\mathcal{T}y := \tau y$, 当 $(m - 1)\theta < e(\arg y - \beta) < m\theta$ 时 $\mathcal{T}y := \tau^{1 - m} y$. 对可逆变换 $\Phi$ 记推前为 $(\Phi_* g)(w) := g(\Phi^{-1} w)$. 若某段内每行至多在当时的可取余数处取走一点, 各代表 $y \in F$ 处实际被取点的概率为 $g(y)$, 则段后该行下一可取代表变为 $y$ 的概率恰为原在 $y$ 且未取与原在 $\mathcal{T}^{-1} y$ 且被取的概率之和, 即 $p_{\mathrm{new}} = p - (1 - \mathcal{T}_*) g$. 对 $F$ 上任一满足同行 $m$ 个代表和为 $1$ 的非负分布 $p$, 置

$$
d := p - \frac{1}{m}, \qquad f := \frac{1}{m}\sum_{j=0}^{m-2}(m - 1 - j)\mathcal{T}_*^j d.
$$

因同行上 $\sum_{j=0}^{m-1} \mathcal{T}_*^j d = 0$, 直接相减得 $(1 - \mathcal{T}_*) f = d - \frac{1}{m}\sum_{j=0}^{m-1} \mathcal{T}_*^j d = d$. 又 $f = \frac{1}{m}\sum_{j=0}^{m-1}(m - 1 - j)\mathcal{T}_*^j p - \frac{m - 1}{2m}$, 首项在 $[0, (m - 1)/m]$ 内, 故恒有 $|f| \leqslant (m - 1)/(2m)$.

记绕 $Q_0$ 转角为 $\theta$ 的辅助步为 $H z := Q_0 + \exp(\mathrm{i}\theta)(z - Q_0)$. 对 $n \in m\mathbb{Z}$ 与方向 $\sigma \in \{1, -1\}$, 定义

$$
U_n := \tau^{-n} H^\sigma \tau^n, \qquad V_\sigma(z, t) := \sigma \mathrm{i}\big(z - \exp(-\mathrm{i} e t) Q_0\big),
$$

其中 $U_n$ 依赖 $\sigma$, 平面投影上是绕 $\exp(-\mathrm{i} e n \theta) Q_0$ 旋转 $\sigma\theta$, 在抬起角坐标上定义为取连续小角增量 $O(\theta)$ 的局部提升. 有界集上一致成立 $U_n z = z + \theta V_\sigma(z, n\theta) + O(\theta^2)$, 速度场的径向分量为

$$
\partial_{\mathrm{rad}} V_\sigma(z, t) := \operatorname{Re}\big(\exp(-\mathrm{i}\arg z) V_\sigma(z, t)\big) = \sigma |Q_0| \sin(\arg Q_0 - e t - \arg z).
$$

对延长带内的 $(x, U_n x, \dots, U_n^{m-1} x)$ 与 $n \in m\mathbb{Z}$, 实际选出的 $m$ 个点为 $\tau^n U_n^k x = H^{\sigma k}(\tau^n x)$ ($0 \leqslant k < m$), 构成一个完整的 $H^\sigma$ 轨道 $m$ 点组, 其抬起角坐标位于 $n\theta + e(\arg(U_n^k x) - \beta) = n\theta + O(\theta)$, 且因 $n$ 是 $m$ 的倍数, 沿抬起角折回 $F$ 的代表恰为 $\Pi(U_n^k x)$. 由 [镜轴两侧的分区](geometry.md), 本端沿 $\tau$ 向内预留了三个固定正长的闭抬起角区间, 其后尚有普通选择与末次选择等区间, 在此三区间及 $z = s\exp(\mathrm{i}\beta)$ ($a \leqslant s \leqslant b$) 的邻域上 $|\partial_{\mathrm{rad}} V_+(z, t)|$ 有统一正下界. 当 $\theta$ 充分小时, $\rho(U_n^k x)$ 随 $0 \leqslant k < m$ 严格单调且相邻差至少为正常数乘 $\theta$, 由 $\rho$ 的 $\tau$ 不变性知这 $m$ 个实际点必位于 $m$ 条不同的行.

### 1.2 局部输入条件与本章结论

将以前各批的原始随机变量固定为给定, 本章一切概率与独立性均指仅给定以前各批原始变量后的条件分布, 一次覆盖本端全部行. 记 $h_j > 0$ 为本批小格宽度因子, 本批初始读键由 [跨轴](axis.md) 与 [局部接合](turn.md) 供给而不强求来自平面方格, 只需满足下述三条局部条件, 本章后续各段新增的随机数则按段号, 时刻, 方向及边长 $h_j\theta$ 的首点方格独立赋予, 且各段新增变量均独立于既有变量与以前各批. 在 [镜轴两侧的分区](geometry.md) 的条件下取由 [跨轴](axis.md) 与 [局部接合](turn.md) 给出的统一正下界常数 $\kappa \in (0, 1/m]$. 设目标误差 $\eta > 0$ 充分小, $h_j$ 在 $\eta$ 与本章各段表长选定后取充分小, $\theta$ 最后取充分小. 以前各批的格宽倒数实际可随 $1/\eta$ 按已固定的幂次增长, 它们只以多项式形式进入下文局部线数 $D_1$, 例外参数 $N_0, W_0$, 共键直条条数 $B_i$, 宽度系数 $C_i$ 以及由这些量导出的各段表长 $M_i$ 和对本批 $h_j$ 的精度要求, 而绝不进入各段单行候选数系数 $C_1$, 中间参数 $\gamma_*, \delta, K, R_0$, 总段数 $2 R_0 + 1$ 以及最终 $1/m + O(\eta)$ 的隐含常数, 后一类常数仅依赖固定几何, $m$ 与 $\kappa$, 对先前输入的格宽及具体实现一致成立. 固定以前各批后, 下述三条局部输入中的本批读键表与实际分片线集均同时预列本批所有可能分支, 不根据本批已抽取的随机结果改变线集. 设在抬起延长带附近任意半径 $C\theta$ 的圆盘内满足以下三条输入假设, 局部复杂度多项式的系数可依赖 $C$.

1. 预列全部可能分支后的初始随机分组及禁止触碰的特殊保留半行由至多为 $1/\eta$ 与 $1/h_j$ 多项式条数的确定直线划分决定. 每条行合并其在 $F$ 内 $m$ 个代表的读数后至多读取一张预先固定的本批随机数键清单, 不同键的本批原始随机数相互独立, 不同行的清单允许相交.
2. 圆盘配有一张条数至多为 $B_0$ 的直线表与宽度系数 $C_0$, 两者均为不含 $1/h_j$ 的 $1/\eta$ 多项式, 使盘内读取同一本批键的任意两点 $z_1, z_2$ 必有 $(z_1 - z_2)/\theta$ 落在某表内直线的 $C_0 h_j$ 邻域内. 将单点清单换为同行 $F$ 内 $m$ 个代表清单之并时, 半径 $C\theta$ 盘内两代表 $y_1, y_2$ 经有界步移至 $\tau^{\nu_1} y_1, \tau^{\nu_2} y_2$ ($|\nu_1|, |\nu_2| < m$) 后仍落在同心半径 $(C + mb)\theta$ 盘内, 且 $(\tau^{\nu_1} y_1 - \tau^{\nu_2} y_2)/\theta = (y_1 - y_2)/\theta + \theta^{-1}(\exp(\mathrm{i} e \nu_1\theta) - \exp(\mathrm{i} e \nu_2\theta))y_* + O_{C,m}(\theta)$, 其中 $y_*$ 为盘心, 故将稍大盘直线表按至多 $(2m - 1)^2$ 个向量平移并在 $\theta$ 充分小时加倍 $C_0$ 仍保持此条件.
3. 除去一个由整行组成且在盘内被至多 $N_0$ 条直线的 $W_0\theta^2$ 邻域覆盖的例外集外, 此处 $N_0, W_0$ 为 $1/\eta$ 与 $1/h_j$ 的多项式且例外集已包含全部特殊保留半行与随机格边误差带, 各代表 $y \in F$ 作为初始可取余数的真实条件概率与 $F$ 上某确定阶梯函数 $p(y)$ 相差至多 $\eta$. 理想函数 $p$ 在盘内仅由至多 $D_1$ 条直线决定, $D_1$ 为不含 $1/h_j$ 的 $1/\eta$ 多项式, 且 $p$ 在整个 $F$ 上满足同行和为 $1$ 及 $p \geqslant \kappa$. 在特殊保留半行或原始理想式失效处, 只用不含本批随机格边的理想线判断即可按整行将理想函数 $p$ 延拓为 $1/m$.

在上述假设下, 对充分小的 $\eta > 0$, 存在与 $h_j, \theta$ 无关的正常数 $c_*, C_*$, 使当 $0 < h_j \leqslant c_* \eta^{C_*}$ 且随后取 $\theta > 0$ 充分小时, 可在三个预留角区间内用有限条不随本批抽样结果改变的确定直线, 其等距像及本批 $h_j\theta$ 小格独立原始随机数选出一族实际两两不交的 $H^{\pm 1}$ 轨道 $m$ 点组, 完全不触碰任何保留半行. 在本批随机数的每种实现与本端所有行上, 包括扩大后的全部例外行在内, 所选组均合法, 行首至首删点及相邻删点间的未用点数均为 $m$ 的倍数并按 $\tau$ 恰分为连续 $m$ 点组. 除去在每个 $C\theta$ 盘内仍由 $1/\eta$ 与 $1/h_j$ 多项式条直线的多项式倍 $\theta^2$ 邻域覆盖的扩大整行例外集外, 各行末端剩余段首点可取余数在 $F$ 内各代表处的真实条件概率, 包括各次试选失败时的实际分布在内, 均为 $1/m + O(\eta)$, 其中 $O(\eta)$ 的隐含常数仅依赖固定几何, $m$ 与 $\kappa$. 剩余段继续满足上述三条局部条件并可取新理想分布为常数 $1/m$, 沿抬起角移至同一角支远处共同主射线带并允许有界余步时窄直条界同样保持.

## 2. 圆弧近线估计与抬起折回误差

对任意整数 $l, \nu \in \mathbb{Z}$, 由 $U_n^l$ 绕 $\exp(-\mathrm{i} e n \theta) Q_0$ 旋转 $l\sigma\theta$ 的公式直接相减得

$$
U_n^l \tau^\nu y - \tau^\nu U_n^l y = \big(\exp(\mathrm{i} l \sigma \theta) - 1\big)\big(\exp(\mathrm{i} e \nu \theta) - 1\big)\exp(-\mathrm{i} e n \theta) Q_0,
$$

故在平面投影上恒有 $|U_n^l \tau^\nu y - \tau^\nu U_n^l y| \leqslant |l|\,|\nu|\,|Q_0|\,\theta^2$, 在离原点有正距离的局部抬起角支上两点的抬起角之差亦为 $O(|l|\,|\nu|\,\theta^2)$.

设闭角区间 $I_*$ 满足 $0 < |I_*| \leqslant \pi$, 圆弧 $t \mapsto c_0 + R_{\mathrm{arc}}\exp(-\mathrm{i} e t + \mathrm{i}\phi_0)$ ($t \in I_*$) 的半径 $R_{\mathrm{arc}} > 0$. 圆弧到平面任一直线的有向距离形如 $d_0 + R_{\mathrm{arc}}\cos(e t - \phi_1)$, 余弦函数将 $I_*$ 至多分成 $3$ 个不含内部极值的单调闭区间. 在任一落在 $[k\pi, (k + 1)\pi]$ 内的单调支上, 满足距离不超过 $\varepsilon > 0$ 的参数集若非空则为闭区间 $[\alpha_-, \alpha_+]$, 满足 $R_{\mathrm{arc}}|\cos\alpha_+ - \cos\alpha_-| \leqslant 2\varepsilon$. 记 $\Delta := (\alpha_+ - \alpha_-)/2 \in [0, \pi/2]$ 及 $\bar{\alpha} := (\alpha_+ + \alpha_-)/2 - k\pi \in [\Delta, \pi - \Delta]$, 由 $\sin u \geqslant (2/\pi) u$ ($u \in [0, \pi/2]$) 有

$$
|\cos\alpha_+ - \cos\alpha_-| = 2 \sin\Delta \, \sin\bar{\alpha} \geqslant 2\sin^2\Delta \geqslant \frac{2}{\pi^2}(\alpha_+ - \alpha_-)^2,
$$

故 $\alpha_+ - \alpha_- \leqslant \pi\sqrt{\varepsilon / R_{\mathrm{arc}}}$, 整个 $I_*$ 上落入该直线 $\varepsilon$ 邻域的参数测度不超过 $3\pi\sqrt{\varepsilon / R_{\mathrm{arc}}}$. 将 $I_*$ 均分为 $M \geqslant 1$ 份取中点并向最近的 $m\theta$ 整数倍圆整得 $t_1, \dots, t_M$, 设 $m\theta \leqslant |I_*|/(2M)$, 因圆整误差至多 $m\theta / 2 \leqslant |I_*|/(4M)$ 而首末中点距 $I_*$ 两端均为 $|I_*|/(2M)$, 全部圆整点均留在 $I_*$ 内且相邻间距至少为 $|I_*|/M - m\theta \geqslant |I_*|/(2M)$, 在上述至多 $3$ 个长度不超过 $\pi\sqrt{\varepsilon / R_{\mathrm{arc}}}$ 的参数区间上逐个计算命中点数均不超过 $1 + 2 M (\alpha_+ - \alpha_-)/|I_*|$, 对至多 $3$ 个区间加和再除以 $M$, 该比例直接控制为

$$
\frac{3}{M} + \frac{6\pi}{|I_*|}\sqrt{\frac{\varepsilon}{R_{\mathrm{arc}}}}.
$$

设支于 $F$ 上的有界函数 $w$ 在每个半径 $O(\theta)$ 的圆盘内由至多 $D'$ 条直线裁出. 只在抬起角坐标 $e(\arg z - \beta) \in \mathbb{R}$ 上对 $w$ 作 $m\theta$ 周期延拓 $w^{\mathrm{per}}$, 即当 $a < \rho(z) < b$ 时取唯一整数 $\nu$ 使 $0 < e(\arg z - \beta) - m\nu\theta < m\theta$ 并置 $w^{\mathrm{per}}(z) := w(\tau^{-m\nu} z)$, 当 $\rho(z) \notin (a, b)$ 时置 $w^{\mathrm{per}}(z) := 0$. 对固定正整数 $L_*$, 整数 $1 \leqslant l \leqslant L_*$ 与 $y \in F$, 局部提升 $U_{n_\mu}^{-l}$ 仅把抬起角连续改变 $O_{L_*}(\theta)$, 故 $(\Pi (U_{n_\mu}^l)_* w)(y)$ 与 $w^{\mathrm{per}}(U_{n_\mu}^{-l} y)$ 在同一局部抬起支上只涉及 $|\nu| \leqslant C_{m,L_*}$ 的有界项, 逐项比较 $w(U_{n_\mu}^{-l} \tau^{m\nu} y)$ 与 $w(\tau^{m\nu} U_{n_\mu}^{-l} y)$. 两点相差 $O_{m,L_*}(\theta^2)$, 而 $\tau^{m\nu} U_{n_\mu}^{-l} y$ 随圆整角 $t_\mu = n_\mu\theta \in I_*$ 沿半径 $2\sin(l\theta / 2)|Q_0| \geqslant (2/\pi)|Q_0|\theta$ ($L_*\theta \leqslant \pi$) 的圆弧运动. 对局部盘内至多 $C_{m,L_*}(1 + D')$ 条分界线与量距边应用圆弧抽样界, 段内时刻平均误差一致不超过 $C_{m,L_*,|I_*|}(1 + D')\|w\|_\infty(\sqrt{\theta} + 1/M)$. 将 $\tau^{m\nu} y$ 换为代表 $\mathcal{T}^{-1} y$ 的 $\tau^{m\nu - 1} y$, 同样可得 $\mathcal{T}_* \Pi (U_{n_\mu}^l)_* w(y)$ 与 $w^{\mathrm{per}}(\tau^{-1} U_{n_\mu}^{-l} y)$ 的时刻平均差满足同一上界, 而 $l = 0$ 时无误差.

## 3. 前两区间的分段非负平均

在缩小 $\theta$ 之前, 先在前两个预留闭抬起角区间内部选定闭子区间 $I_1, I_2$, 使两者离各自预留区边界均留有固定正余量, 满足 $\max I_1 < \min I_2$, 且任意 $s \in I_1$ 与 $t \in I_2$ 之差离 $\pi\mathbb{Z}$ 有统一正距离. 进一步将 $I_1, I_2$ 取短, 使对任意 $(\sigma_1, \sigma_2) \in \{1, -1\}^2$, 映射 $(s, t) \mapsto \sigma_1 \exp(-\mathrm{i} e s) + \sigma_2 \exp(-\mathrm{i} e t)$ 在 $I_1 \times I_2$ 上的导数矩阵与中心处之差小于中心处最小奇异值的一半, 从而在 $I_1 \times I_2$ 上单射. 将 $I_1$ 与 $I_2$ 按抬起角递增次序各自均分为 $R_0$ 个相邻子段, 依次编号为第 $i = 1, \dots, 2 R_0$ 段. 第 $i$ 段均分取 $M_i$ 个等距中点并向 $m\theta$ 圆整得时刻表, 因所有 $R_0, M_i$ 都在 $\theta$ 缩小前固定, 每段首末中点离该段两端各有固定正距离, 当最后取 $\theta$ 充分小时, 第 $i$ 段任意候选的实际点抬起角 $n\theta + O_{m,K}(\theta)$ 必严格落在该子段内部并严格位于第 $i - 1$ 段一切实际点之后.

在整条实轴上定义连续函数 $\alpha$, 使其在 $(-\infty, a + (b - a)/3]$ 上恒为 $1$, 在 $[a + (b - a)/3, a + 2(b - a)/3]$ 上线性降至 $0$, 在 $[a + 2(b - a)/3, +\infty)$ 上恒为 $0$, 从而当 $\rho(y)$ 靠近 $b$ 使 $|y| \leqslant \rho(y)\sec(\theta / 2)$ 略超 $b$ 时 $\alpha(|y|)$ 仍按端点常值正常定义. 在 $I_1$ 与 $I_2$ 上分别由真正速度 $\partial_{\mathrm{rad}} V_\sigma(z, t)$ 的固定非零符号选定方向, 在该窗上使 $\partial_{\mathrm{rad}} V_\sigma > 0$ 的向内增径方向置 $\alpha_\sigma := \alpha$, 使 $\partial_{\mathrm{rad}} V_\sigma < 0$ 的向内减径方向置 $\alpha_\sigma := 1 - \alpha$. 按量距 $\rho$ 将 $a < \rho(z) < b$ 均分为宽与 $\theta$ 同阶的径段取中点 $\alpha_\sigma$ 值作为阶梯函数 $\widehat{\alpha}_\sigma(z)$, 满足 $a < \rho(z) < b$ 外另作截断置零. 在带内恒有 $\widehat{\alpha}_+ + \widehat{\alpha}_- = 1$, 且 $\widehat{\alpha}_\sigma$ 沿抬起角的单步 $\tau$ 精确不变.

给定 $\delta \in (0, \kappa / 10)$ 与正整数 $K$, 置 $L_* := mK$. 第一区间各段共用初始理想分布 $p^{(0)} := p$, 第二区间各段共用第一区间结束时的理想分布 $p^{(R_0)}$. 记当前大区间起始理想分布为 $p_{\mathrm{win}} = 1/m + d_{\mathrm{win}}$, 对应势函数为 $f_{\mathrm{win}}$. 在第 $i$ 段每个时刻 $n\theta$, 方向 $\sigma$, 点 $x \in F$ 及 $0 \leqslant j < K$ 处, 向首点为 $U_n^{mj} x$ 与 $U_n^{mj+1} x$ 的两组分别赋非负权 $\frac{1}{R_0 M_i}\widehat{\alpha}_\sigma(x)(1 \pm f_{\mathrm{win}}(x))$, 因真正速度方向与 $\widehat{\alpha}_\sigma$ 支撑一致, 所有获正权组的 $m$ 个成员均严格留在 $a < \rho < b$ 与固定倍 $\theta$ 抬起延长带内. 将同一段内同一时刻 $n\theta$, 同一方向 $\sigma$ 与同一首点 $z$ 的重复赋权预先合并相加, 得单候选预定权

$$
q^{(i)}_{n,\sigma}(z) := \frac{1}{R_0 M_i}\sum_{j=0}^{K-1}\Big(\mathbf{1}_F(U_n^{-mj} z)\widehat{\alpha}_\sigma(U_n^{-mj} z)\big(1 + f_{\mathrm{win}}(U_n^{-mj} z)\big) + \mathbf{1}_F(U_n^{-(mj+1)} z)\widehat{\alpha}_\sigma(U_n^{-(mj+1)} z)\big(1 - f_{\mathrm{win}}(U_n^{-(mj+1)} z)\big)\Big),
$$

满足 $0 \leqslant q^{(i)}_{n,\sigma}(z) \leqslant 4K / (R_0 M_i)$. 记 $(\mathcal{A} q^{(i)})(y) := \Pi \sum_{n,\sigma}\sum_{k=0}^{m-1}(U_n^k)_* q^{(i)}_{n,\sigma}(y)$. 折回前对 $k$ 与 $j$ 求和时, 含 $f_{\mathrm{win}}$ 项望远镜相消为 $\frac{1}{R_0 M_i}(w_\sigma - (U_n^{L_*})_* w_\sigma)$ ($w_\sigma := \widehat{\alpha}_\sigma f_{\mathrm{win}}\mathbf{1}_F$), 常数项在抬起角 $m\theta$ 周期延拓后等于沿 $\tau$ 不变的 $\widehat{\alpha}_\sigma$, 在 $(1 - \mathcal{T}_*)\Pi$ 下完全抵消而仅剩 §2 的交换误差. 又在抬起角坐标上有 $w_\sigma^{\mathrm{per}}(z) - w_\sigma^{\mathrm{per}}(\tau^{-1} z) = (\widehat{\alpha}_\sigma d_{\mathrm{win}})^{\mathrm{per}}(z)$, 故若 $p_{\mathrm{win}}$ 局部线数不超过 $D'$, 则

$$
\big((1 - \mathcal{T}_*)\mathcal{A} q^{(i)}\big)(y) = \frac{1}{R_0}\left(d_{\mathrm{win}}(y) - \frac{1}{M_i}\sum_{\mu=1}^{M_i}\sum_{\sigma \in \{1,-1\}}(\widehat{\alpha}_\sigma d_{\mathrm{win}})^{\mathrm{per}}\big(U_{n_{i,\mu}}^{-L_*} y\big)\right) + E_i(y),
$$

其中 $\|E_i\|_\infty \leqslant C_{m,K,R_0}(1 + D')(\sqrt{\theta} + 1/M_i)$. 若 $p_{\mathrm{win}} \geqslant \kappa_{\mathrm{win}}$, 因 $\kappa_{\mathrm{win}} - 1/m \leqslant 0$, 用端点常值延拓后的 $\alpha_\sigma(|y|)$ 逼近带内的 $\widehat{\alpha}_\sigma(U_{n_{i,\mu}}^{-L_*} y)$, 带外置零不减下界, 故大区间内任一中间段后的理想分布均不小于 $\kappa_{\mathrm{win}} - C_{m,K}\theta - \sum_\nu \|E_\nu\|_\infty$, 走满 $R_0$ 段时未移位的 $d_{\mathrm{win}}(y)$ 精确消去.

第一区间各表长 $M_1, \dots, M_{R_0}$ 固定后, $p^{(R_0)}$ 的局部线数界 $D_2$ 可依赖第一区间的表长而不依赖 $\theta$ 与第二区间表长. 离散平均与下段连续换元在两个大区间上各有两种辅助方向选择, 先按窗给定第一区间方向 $\sigma_1 \in \{1, -1\}$ 与第二区间方向 $\sigma_2 \in \{1, -1\}$ 逐支估计, 最后将四支估计相加. 估计 $d^{(2R_0)}(y)$ 时先固定第一区间时刻表, 在给定方向 $\sigma_2$ 下将第二区间各段对 $d^{(R_0)}$ 的离散平均换为 $t \in I_2$ 的连续平均 $U(t) z := \exp(-\mathrm{i} e t) Q_0 + \exp(\mathrm{i}\sigma_2\theta)(z - \exp(-\mathrm{i} e t) Q_0)$, 由 §2 得误差 $O_{m,K,R_0}((1 + D_2)\max_{i > R_0}\sqrt{1/M_i + \theta})$. 随后对每个固定的 $t \in I_2$, 在抬起角坐标中求方向 $\sigma_2$ 下的中间反查点 $z_2 := U(t)^{-L_*} y$ 并先核对其量距 $\rho(z_2)$. 若 $\rho(z_2) \notin (a, b)$, 则中间项 $(\widehat{\alpha}_{\sigma_2} d^{(R_0)})^{\mathrm{per}}(z_2)$ 直接为零. 仅当 $a < \rho(z_2) < b$ 时才在抬起角坐标上取其唯一折回代表 $\tau^{m\nu} z_2 \in F$, 其中 $|\nu| \leqslant C_{m,K}$, 代入第一区间给定方向 $\sigma_1$ 的和式后将 $\tau^{m\nu}$ 与第一区间反查交换, 并把第一区间离散平均换为 $s \in I_1$ 的连续平均. 此步直接作用于初始的 $(\widehat{\alpha}_{\sigma_1} d)^{\mathrm{per}}$, 误差只乘初始线数 $(1 + D_1)$ 而不乘第二区间的线数 $D_2$.

在连续双积分中将两处 $\widehat{\alpha}_\sigma$ 换为 $\alpha_{\sigma_2}(|y|)$ 与 $\alpha_{\sigma_1}(|y|)$ 仅差 $O_{m,K}(\theta)$. 中间量距条件 $a < \rho(z_2) < b$ 可换为 $a < |y| - \theta L_* \partial_{\mathrm{rad}} V_{\sigma_2}(y, t) < b$, 其中 $\partial_{\mathrm{rad}} V_{\sigma_2}(y, t) = \sigma_2 |Q_0| \sin(\arg Q_0 - e t - \arg y)$, 由 §2 知测度误差为 $O_{m,K}(\sqrt{\theta})$ 且在 $I_2$ 内至多切出 $3$ 个子区间. 再在同一局部抬起支上将二步反查终点 $U(s)^{-L_*} z_2$ 换为 $y - \theta L_* V_{\sigma_2}(y, t) - \theta L_* V_{\sigma_1}(y, s)$, 差为 $O_{m,K}(\theta^2)$, 固定 $t$ 对 $s$ 用 §2 知误差为 $O_{m,K}((1 + D_1)\sqrt{\theta})$. 令 $z = y + \theta\xi$, 映射 $(s, t) \mapsto \xi := -L_* V_{\sigma_2}(y, t) - L_* V_{\sigma_1}(y, s)$ 关于 $s, t$ 的偏导分别为 $\sigma_1 e L_* Q_0 \exp(-\mathrm{i} e s)$ 与 $\sigma_2 e L_* Q_0 \exp(-\mathrm{i} e t)$, 雅可比行列式模 $L_*^2 |Q_0|^2 |\sin(e(t - s))| \geqslant c L_*^2$. 换元后参数域内至多 $3$ 个矩形的边界映成有界条关于参数导数为 $O(L_*)$ 的光滑曲线, 在 $y$ 所在的局部抬起支上积分化为 $d^{\mathrm{per}}(y + \theta\xi)$ 与支撑直径 $O(L_*)$ 的非负平面密度乘积积分, 在边界以外密度为 $O(L_*^{-2})$, 梯度为 $O(L_*^{-3})$, 常数不依赖 $K$. 在该局部支上作用 $\tau^j$ ($0 \leqslant j < m$) 对应保面积刚体运动 $\xi \mapsto \exp(\mathrm{i} e j \theta)\xi + \theta^{-1}(\exp(\mathrm{i} e j \theta) - 1)y$, 当 $L_*\theta \leqslant 1$ 时在支撑上移动点至多 $O_m(1)$. 上述有界条导数 $O(L_*)$ 的边界曲线其宽 $O_m(1)$ 的边带面积为 $O_m(L_*)$, 乘以密度上界 $O(L_*^{-2})$ 得 $O_m(1/L_*)$, 剩余内部区域面积为 $O(L_*^2)$, 乘以位移 $O_m(1)$ 与梯度上界 $O(L_*^{-3})$ 亦得 $O_m(1/L_*)$, 故密度的 $L^1$ 改变量为 $O_m(1/L_*)$. 因局部抬起支上 $\sum_{j=0}^{m-1} d^{\mathrm{per}}(\tau^j z) = 0$, 保面积换元给出连续积分一致不超过 $C_m / (mK)$. 先取 $K$ 大, 再定 $R_0$, 依次放大第一区间与第二区间的 $M_i$ 并取 $\theta$ 充分小, 即有 $\|d^{(2R_0)}\|_\infty \leqslant \delta$ 且中途理想分布均至少为 $\kappa - \delta$.

## 4. 第三区间的有号校正与非负基准权

在第三个预留闭抬起角区间内部预先固定留有正余量的闭子区间 $I$, 满足 $\max I_2 < \min I$. 对截线点 $z_0 = s_0\exp(\mathrm{i}\beta)$ ($a \leqslant s_0 \leqslant b$), 由 $I$ 上的真正径向速度 $\partial_{\mathrm{rad}} V_\sigma(z_0, t)$ 选定严格向 $(a, b)$ 内部推进的符号 $\sigma \in \{1, -1\}$, 即 $s_0 \leqslant (a + b)/2$ 时取 $\partial_{\mathrm{rad}} V_\sigma > 0$, $s_0 > (a + b)/2$ 时取 $\partial_{\mathrm{rad}} V_\sigma < 0$, 记 $v(t) := V_\sigma(z_0, t)$. 在 $I$ 内部取 $p_1 - p_2 \notin \pi\mathbb{Z}$ 的两角 $p_1, p_2$ 与点 $t_*$, 则导向量

$$
v'(p_1) = -\sigma e Q_0 \exp(-\mathrm{i} e p_1), \qquad v'(p_2) = -\sigma e Q_0 \exp(-\mathrm{i} e p_2)
$$

实线性独立且不依赖 $z_0$. 置 $p_k(t) := p_k + t - t_*$ ($k = 1, 2$), 对充分大的 $4$ 的倍数 $N$ 与每个 $1 \leqslant j < m$, 由逆函数定理与紧性在统一闭邻域 $I_0 \Subset I$ 上解出 $\sum_{k=1}^2(v(p_k(t) + b_k(t)) - v(p_k(t))) = \frac{4j}{mN} v(t)$, 使 $p_k(t) + b_k(t) \in I$ 且 $|b_k'(t)| \leqslant 1/2$. 将两对差各重复 $N/4$ 次并把全部 $N/2$ 个正项 $\varepsilon_l = +1$ 排在 $N/2$ 个负项 $\varepsilon_l = -1$ 之前, 得 $j v(t) = m\sum_{l=1}^N \varepsilon_l v(t_l(t))$ ($t \in I_0$), 各 $1/2 \leqslant t_l'(t) \leqslant 3/2$, 且因先走正步后走负步而终点 $j \geqslant 1$ 仍向内, 全部非起点中间部分和及子步均有统一正的向内径向余量.

将第三区间作为第 $i = 2 R_0 + 1$ 段, 记 $p^{(2R_0)}$ 的局部线数界为 $D_3$, 对应 $d^{(2R_0)}$ 的势函数为 $f$, 有 $\|f\|_\infty \leqslant m\delta$. 在 $I$ 内均分取 $M_i$ 个中点向 $m\theta$ 圆整得时刻表, 落在 $I_0$ 内的有 $M_0 \asymp M_i$ 个. 按 $\rho$ 在 $(a + b)/2$ 两侧均分宽与 $1/M_i$ 同阶的径段, 令函数 $f_\nu$ 在一般点上取 $f$ 在第 $\nu$ 个实际径段与 $F$ 交集内的值而在该交集外取零. 取该径段对应的圆半径中点 $s_0$ 定出截线点 $z_0 = s_0\exp(\mathrm{i}\beta)$, 同一径段统一使用上段在 $z_0$ 处给出的向内方向 $\sigma$ 与光滑解 $t_l(t)$. 对 $I_0$ 内每个表内时刻 $t = n\theta$ 与 $1 \leqslant j < m$, 将各 $t_l(t)$ 圆整为 $I$ 表内最近时刻 $n_l\theta$, 沿局部提升置 $P_{\nu,j,t} := U_{n_N}^{\varepsilon_N m} \cdots U_{n_1}^{\varepsilon_1 m}$. 对落在第 $\nu$ 个实际径段与 $F$ 交集内的任意起点 $x$, 因 $|x - z_0| = O(1/M_i + \theta)$ 且 $\theta \ll 1/M_i$, 冻结位置与圆整时刻的误差给出 $|P_{\nu,j,t} x - U_n^j x| \leqslant C_m \theta / M_i$, 同时由严格向内径向余量知 $U_n^k x$ ($0 \leqslant k < m$) 以及 $P_{\nu,j,t} x$ 的全部非起点中间步与过渡子步均严格留在 $a < \rho < b$ 与固定倍 $\theta$ 抬起延长带内.

将 $\frac{1}{m M_0}\sum_{t \in I_0}\big(\sum_{k=0}^{m-1}(U_n^k)_* f_\nu + \sum_{j=1}^{m-1}(f_\nu - (P_{\nu,j,t})_* f_\nu)\big)$ 沿左乘前缀逐级展开, 设第 $l - 1$ 步前缀推前函数为 $g_{l-1}$. 正步 $\varepsilon_l = +1$ 时 $g_{l-1} - (U_{n_l}^m)_* g_{l-1} = \sum_{k=0}^{m-1}(U_{n_l}^k)_*(g_{l-1} - (U_{n_l})_* g_{l-1})$ 是首点在 $z$ 权为 $+g_{l-1}(z)$ 与首点在 $U_{n_l} z$ 权为 $-g_{l-1}(z)$ 的两组之差, 历经 $U_{n_l}^0 z$ 至 $U_{n_l}^m z$. 负步 $\varepsilon_l = -1$ 时 $g_{l-1} - (U_{n_l}^{-m})_* g_{l-1} = \sum_{k=0}^{m-1}(U_{n_l}^k)_*((U_{n_l}^{-m+1})_* g_{l-1} - (U_{n_l}^{-m})_* g_{l-1})$ 是首点在 $U_{n_l}^{-m+1} z$ 权为 $+g_{l-1}(z)$ 与首点在 $U_{n_l}^{-m} z$ 权为 $-g_{l-1}(z)$ 的两组之差, 历经 $U_{n_l}^{-m} z$ 至 $U_{n_l}^0 z$. 当 $z$ 来自第 $\nu$ 个实际径段与 $F$ 交集内起点 $x$ 的前缀像时, 两组全部成员均合法留在带内. 对全体径段求和并按相同 $(n', \sigma', z)$ 合并得有号权 $w_{n',\sigma'}(z)$. 对给定首点 $z$ 沿有界长前缀词反查起点只移动 $O_m(\theta)$, 至多落入 $O(1)$ 个宽约 $1/M_i$ 的径段, 再结合导数界 $1/2 \leqslant t_l' \leqslant 3/2$ 知每个表内时刻 $n'\theta$ 在固定步号下仅被 $O(1)$ 个 $t \in I_0$ 圆整命中, 故合并重数有界且 $|w_{n',\sigma'}| \leqslant C_m' \delta / M_i$.

考察折回前总推前与 $f$ 之差 $\frac{1}{m M_0}\sum_\nu \sum_{t \in I_0}\sum_{j=1}^{m-1}\big(f_\nu(U_n^{-j} y) - f_\nu(P_{\nu,j,t}^{-1} y)\big)$. 因一切正负权组均留在有界倍 $\theta$ 抬起延长带内, 只需对位于该有界抬起延长带内的测试点 $y$ 估计, 带外各项恒为零. 对给定的 $y, \nu, j, t$, 若两逆像 $U_n^{-j} y$ 与 $P_{\nu,j,t}^{-1} y$ 均不在第 $\nu$ 个实际径段与 $F$ 的交集内, 则该项差值为零. 若至少有一个逆像落在该实际径段与 $F$ 的交集内, 分两种情况直接对该逆像应用首段已证的正向估计与平面等距性, 当 $x_1 := U_n^{-j} y$ 在该交集内时有 $|U_n^{-j} y - P_{\nu,j,t}^{-1} y| = |P_{\nu,j,t} x_1 - y| = |P_{\nu,j,t} x_1 - U_n^j x_1| \leqslant C_m \theta / M_i$, 当 $x_2 := P_{\nu,j,t}^{-1} y$ 在该交集内时同样有 $|U_n^{-j} y - P_{\nu,j,t}^{-1} y| = |U_n^{-j} y - x_2| = |y - U_n^j x_2| = |P_{\nu,j,t} x_2 - U_n^j x_2| \leqslant C_m \theta / M_i$. 又对固定测试点 $y$, 一切可能产生非零贡献的逆像 $U_n^{-j} y$ 与 $P_{\nu,j,t}^{-1} y$ 均落在 $y$ 的固定倍 $O_m(\theta)$ 邻域内, 因径段宽约 $1/M_i$ 且 $\theta \ll 1/M_i$, 该邻域只遇 $O(1)$ 个径段及 $O(1)$ 条径段分界线. 只在 $y$ 的该 $O_m(\theta)$ 邻域内对全部有贡献的径段与至多 $O_m(1 + D_3)$ 条分界线求和, 近线平均误差不再多乘 $M_i$, 对 $1 \leqslant j < m$ 应用 §2 圆弧估计并在折回时利用 $\Pi f = f$ 与有界重数叠回, 得 $\|(1 - \mathcal{T}_*)\mathcal{A} w - d^{(2R_0)}\|_\infty \leqslant C_m'(1 + D_3)/\sqrt{M_i}$.

在抬起实角比 $u = e(\arg z - \beta)/\theta \in \mathbb{R}$ 上, 取大固定整数 $J_*$ 使有号权 $w$ 的抬起角比支撑落在 $[-m J_* + 2, m J_* - 2]$ 内, 离 $[-m J_* + 1/2, m J_* - 1/2]$ 留出固定的角比正余量, 令 $\psi := \mathbf{1}_{[-m J_*, m J_*]} * \mathbf{1}_{[-1/2, 1/2]}$. 在实轴上恒有 $\sum_{l \in \mathbb{Z}} \psi(u + ml) = 2 J_*$ 且每点仅有限项非零, 在 $[-m J_* + 1/2, m J_* - 1/2]$ 上 $\psi = 1$. 按抬起角宽 $\theta / M_i$ ($M_i \geqslant 1$) 的射线分片取中点 $\psi$ 值除以 $M_i$, 因留有上述固定角比余量, 凡与 $w$ 支撑相交的射线扇片中点均落在 $\psi = 1$ 的平坦区内, 在整个有号权支撑上分片基准值精确等于 $1/M_i$. 在 $I$ 的全部 $M_i$ 个表内时刻, 两方向 $\sigma' \in \{1, -1\}$ 及全体满足 $0 \leqslant k < m$ 均有 $a < \rho(U_{n'}^k z) < b$ 的合法首点 $z$ 上以此定义基准权 $w^0_{n',\sigma'}(z)$, 其余处取零. 对 $y \in F$ 在局部抬起支上比较 $(\mathcal{A} w^0)(y)$ 与 $(\mathcal{A} w^0)(\mathcal{T}^{-1} y)$ 时, 有界提升 $|\nu| \leqslant C_m m$ 处本位 $\rho(\tau^\nu y) = \rho(y)$ 必合格, 伙伴量距 $|\rho(U_{n'}^j \tau^\nu y) - \rho(U_{n'}^j y)| \leqslant C_m \theta^2$ ($1 \leqslant |j| < m$) 仅在 §2 给出的 $O_m(\sqrt{\theta} + 1/M_i)$ 比例时刻跨过 $\{a, b\}$, 共同合格时刻上交换误差为 $O_m(\theta + 1/M_i)$ 且周期和精确相消, 故 $\|(1 - \mathcal{T}_*)\mathcal{A} w^0\|_\infty \leqslant C_m(\sqrt{\theta} + 1/M_i)$. 先定小常数 $\gamma_* > 0$ 再取 $\delta$ 小使 $C_m' \delta \leqslant \gamma_*$, 置 $q^{(i)} := w + \gamma_* w^0$, 则 $0 \leqslant q^{(i)} \leqslant 2\gamma_* / M_i$, 取 $M_i \geqslant C_m''(1 + D_3)^2 \eta^{-2}$ 及 $\theta$ 小即得 $\|p^{(2R_0+1)} - 1/m\|_\infty \leqslant \eta$.

## 5. 逐段互斥试选与直条读数归纳

### 5.1 参数次序与例外及共键估计

在每段 $1 \leqslant i \leqslant 2 R_0 + 1$ 中每行至多与 $C_1 M_i$ 个合并候选相交, 这里的系数 $C_1$ 仅由几何与延长倍数决定而不依赖以前各批格宽, 且末段的 $C_1$ 不依赖 $K, R_0$. 固定几何, $m$ 与 $\kappa$ 后, 按不循环次序先由末段 $C_1$ 取定 $\gamma_* \leqslant (\kappa / 4)^m / (4 C_1)$, 次定 $\delta \in (0, \kappa / 10)$, 次定 $K$, 再由前两区间的 $C_1$ 取定 $R_0 \geqslant 8 K C_1 (\kappa / 4)^{-m}$, 以上常数及总段数 $2 R_0 + 1$ 对以前各批的格宽与实现完全一致. 前批复杂度仅以多项式形式进入 $D_1, N_0, W_0$ 及各段递推的 $B_i, C_i$. 随后对 $i = 1, \dots, 2 R_0 + 1$ 依次选定表长 $M_i$, 其中对理想线数界只取该窗开始时已知的线数 $D_1, D_2$ 或 $D_3$ 以及前一层已定的 $B_{i-1}$, 不以包含本层之后的数据作前提, 将前两区间各段的离散与近线误差逐段压至 $\eta$ 与 $\delta / (6 R_0)$ 的较小者以下以把前两区间末理想偏差压至 $\delta$, 把末段含 $D_3$ 的分片近线误差压至 $\eta$ 以下, 并令 $M_i \geqslant B_{i-1}/\eta$, 此处 $B_{i-1}, C_{i-1}$ 仅依赖 $M_1, \dots, M_{i-1}$ 而不含 $1/h_j$. 全部 $M_i$ 及直到末段最终输出的全部 $B_i, C_i$ ($0 \leqslant i \leqslant 2 R_0 + 1$) 均固定且不含 $1/h_j$ 后, 记大参数 $X > 1$ 与正指数 $w$ 下的末误差为 $\eta = X^{-w}$, 取本批格宽因子 $h_j > 0$ 使 $\sqrt{2} h_j$ 小于同行冲突首点间距几何常数, 且对包含最终输出在内的全部 $0 \leqslant i \leqslant 2 R_0 + 1$ 加强满足 $B_i\sqrt{C_i h_j} \leqslant X^{-w-1} \leqslant \eta$ 及 $h_j \leqslant X^{-w-1}$. 这样每段中含已知线数与 $B_{i-1}, C_{i-1}$ 的近线, 分片与共键损失在累加前已逐项压至几何常数乘 $\eta$ 以内, 再对固定的 $2 R_0 + 1$ 段求和时误差常数绝不随前批格宽发散, 从而对只依赖固定几何, $m, \kappa$ 的小门槛以下的任意 $\eta > 0$, 全程累计损失小于 $\kappa / 4$, 每段开始前非例外行各余数的真实条件概率始终至少为 $\kappa / 2$. 转角 $\theta$ 最后才随 $X$ 取定, 本章有限处对 $\theta$ 充分小的要求, 包括段间中点角余量, 近线项 $\sqrt{\theta} \leqslant 1/M_i$ 及刚体复合高阶项小于 $\min(C_{i-1} h_j, h_j / 2)$, 均只需 $1/\theta = r / (2\pi)$ 大于关于 $X$ 的有限次多项式即上述精度的有限次倒数多项式, 在主稿 $\ln r = \ln^6 J + O(1)$ 的参数选取下自然满足.

真实执行第 $i$ 段前, 合并权为零的候选一律不参与试选, 冲突或保留, 同时先将 $m$ 个实际成员触碰任何特殊保留半行的正权合并候选整组删去, 这只须将保留半行的分片线沿 $m$ 个角色拉回即可在开室上确定判断. 分析中从已含全部保留半行的初始例外集出发, 每过一段都将前段例外集沿本段全部角色配对关系 $\tau^{\nu_1} U_n^{a-b} \tau^{\nu_2}$ ($0 \leqslant a, b < m$, $|\nu_1|, |\nu_2| \leqslant C_{m,K}$) 的 $O_{m,K}(M_i)$ 个等距像并入例外集, 邻域半宽保持 $W_0\theta^2$ 而局部线数只乘 $O_{m,K}(M_i)$. 经 $2 R_0 + 1$ 层有限反查扩大后, 删去碰保留半行候选对各段产生的一切直接与间接影响全部落入扩大例外集内, 扩大后仍非例外的行在本段不损失任何碰保留半行候选且不碰任何前段例外行.

固定第 $i$ 段扩大后仍非例外的一行及其代表 $y \in F$, 在固定本行余数, 折回提升 $\tilde{z} = \tau^{\nu_1} y$, 角色 $a$, 方向 $\sigma$, 两相异角色 $b_1 \neq b_2$ 及两成员折回整数 $\nu'_1, \nu'_2$ 的 $O_{m,K}(1)$ 个分支下, 若两成员代表 $y_1(n) = \tau^{m\nu'_1} U_n^{b_1 - a}\tilde{z}$ 与 $y_2(n) = \tau^{m\nu'_2} U_n^{b_2 - a}\tilde{z}$ 的前段读键表相交, 因 $(\tau^{m\nu'_1} w_1 - \tau^{m\nu'_2} w_2)/\theta = (w_1 - w_2)/\theta + \theta^{-1}(\exp(\mathrm{i} e m\nu'_1\theta) - \exp(\mathrm{i} e m\nu'_2\theta))y + O_{m,K}(\theta)$, 在 $\theta$ 充分小时归一化差

$$
\frac{U_n^{b_1 - a}\tilde{z} - U_n^{b_2 - a}\tilde{z}}{\theta} = \frac{D^{b_1 - a} - D^{b_2 - a}}{\theta}\big(\tilde{z} - \exp(-\mathrm{i} e n \theta) Q_0\big), \qquad D := \exp(\mathrm{i}\sigma\theta)
$$

必落入同心 $O_{m,K}(\theta)$ 圆盘内某条平移表直线的 $2 C_{i-1} h_j$ 邻域. 右端随 $n\theta$ 沿半径至少 $(2/\pi)|Q_0|$ 的圆弧运动, 由 §2 对 $B_{i-1}$ 条直线求和知该行至多有 $C_{m,K,R_0} B_{i-1}(\sqrt{C_{i-1} h_j} + 1/M_i) M_i \leqslant 2 C_{m,K,R_0} \eta M_i$ 个候选涉及旧键相交, 系数仅依赖固定几何与 $m, K, R_0$. 其余每个正权候选的 $m$ 条成员行读键表两两不交, 由本批不同键随机数的独立性, 这 $m$ 条行在本段前同时处于所需余数的真实条件联合概率 $P$ 恰为各行真实条件概率之积, 满足 $P \geqslant (\kappa / 2)^m$.

### 5.2 区分身份与共格的互斥落实及读数归纳

在完成相同 $(n, \sigma, z)$ 的候选合并, 剔除零权候选及删去碰保留半行候选之后, 再赋第 $i$ 段边长 $h_j\theta$ 方格网的独立随机数. 每个键含段号 $i$, 时刻 $n\theta$, 方向 $\sigma$ 与首点方格, 配成功概率 $\alpha := 1/(2 C_1 M_i)$ 的独立试选开关和 $[0, 1)$ 上均匀的独立保留数. 对幸存的正权合并候选 $c = (n, \sigma, z)$, 全体相邻行正权幸存冲突分支形如 $(n', \sigma', \Gamma(z))$, 其中 $\Gamma = U_{n'}^{-a'} \tau^\nu U_n^b$ 取遍有界乘 $M_i$ 个保向刚体运动. 反查精确排除候选自身并区分身份相同与共格时, 对 $(n', \sigma') = (n, \sigma)$ 且 $\Gamma$ 恒为恒等映射的自身分支直接剔除, 对同一 $(n', \sigma')$ 下两个完全相同的刚体运动合并为同一冲突候选, 而对任意两个不恒等的保向刚体运动 $\Gamma_1, \Gamma_2$, 方程 $\Gamma_1(z) = \Gamma_2(z)$ 在平面上至多只有一个孤立解点, 过每个此类孤立点各引一条直线并入分片线与例外直线. 于是在二维开室的每个一般点上, 不同刚体运动分支代表身份互异的候选, 其中落入同一 $h_j\theta$ 方格的不同正权幸存冲突候选属于共格而共用一个试选键, 在有效冲突试选键数 $l \leqslant m C_1 M_i$ 中只数一次. 另一方面, 与候选 $c$ 冲突的任何相异候选 $c' = (n', \sigma', z') \neq c$ 绝不与 $c$ 共用试选键, 因为若 $(n', \sigma') \neq (n, \sigma)$ 则键已不同, 而同一 $(n, \sigma)$ 下必有 $z' \neq z$, 若同角色 $k$ 处 $U_n^k z'$ 与 $U_n^k z$ 落入同行则两点在有界抬起支上相差非零步主步且径向距离有正下界, 故存在几何正常数 $c_*$ 使 $|z' - z| = |U_n^k z' - U_n^k z| \geqslant c_*\theta$, 若异角色 $k_1 \neq k_2$ 处 $U_n^{k_1} z'$ 与 $U_n^{k_2} z$ 落入同行, 因 $\rho$ 在同一行上恒定且满足 $|\rho(w_1) - \rho(w_2)| \leqslant |w_1 - w_2|$, 结合异角色间量距间隔的正下界同样有 $|z' - z| = |U_n^{k_1} z' - U_n^{k_1} z| \geqslant |\rho(U_n^{k_1} z') - \rho(U_n^{k_1} z)| = |\rho(U_n^{k_2} z) - \rho(U_n^{k_1} z)| \geqslant c_*\theta > \sqrt{2} h_j\theta$.

记 $P$ 为本批前 $i - 1$ 段全部有限随机选择下 $c$ 的 $m$ 条行在本段前同时具有所需余数的真实条件联合概率. 规定幸存正权候选 $c$ 在第 $i$ 段获采用当且仅当自身试选成功, 全部 $l$ 个有效冲突试选键均失败, 前段结束时 $m$ 条行实际余数恰相符, $P \geqslant (\kappa / 2)^m$, 且保留随机数小于 $q^{(i)}_{n,\sigma}(z)/(P \alpha (1 - \alpha)^l)$. 由 $(1 - \alpha)^l \geqslant 4^{-\alpha m C_1 M_i} = 2^{-m}$ 及 §5.1 对 $\gamma_*, R_0$ 的选取知该比值在 $P \geqslant (\kappa / 2)^m$ 时不超过 $1$. 在一切实现及一切例外与非例外行上, 保留半行从不被碰, 每行每段至多采用一次且各次所删点间的空隙恒为 $m$ 的倍数, 试选或保留失败的行余数不变. 在扩大例外以外的非例外行上, 满足 $P \geqslant (\kappa / 2)^m$ 的候选实际采用概率精确等于 $q^{(i)}_{n,\sigma}(z)$, 受损的至多 $2 C_{m,K,R_0}\eta M_i$ 个候选单权不超过几何常数除以 $M_i$ 且采用概率在 $[0, q^{(i)}_{n,\sigma}(z)]$ 内, 故真实取点概率与 $\mathcal{A} q^{(i)}$ 至多差几何常数乘 $\eta$, 经固定 $2 R_0 + 1$ 段后非例外行各余数的真实条件概率为 $1/m + O(\eta)$.

每行在第 $i$ 段后的确定性读键表由预列支撑范围内一切几何候选分支下全部 $m$ 个伙伴行的旧读键表及本分支与相邻行冲突分支全体的本段键并成, 全程不假设各行无条件独立. 预定权, $l$ 与真实联合概率 $P$ 在旧分片线, 孤立重合点直线, 理想线及本段 $h_j\theta$ 方格线的有限刚体拉回开室上均为确定常值, 不按本批随机结果添线, 局部总线数仍为 $1/\eta$ 与 $1/h_j$ 的多项式. 在以 $y_*$ 为心半径 $C\theta$ 的盘内, 两代表 $y_1, y_2 \in F$ 若经两个局部刚体运动 $\Phi_1, \Phi_2$ 共用旧键或落入同一 $h_j\theta$ 新格, 因 $(\Phi_1(y_1) - \Phi_2(y_2))/\theta = (y_1 - y_2)/\theta + \theta^{-1}(\Phi_1(y_*) - \Phi_2(y_*)) + O_{C,m,K}(\theta)$, 旧键只需将稍大盘的窄直条平移并加倍宽度, 新格点邻域过平移向量任引一直线即并入宽 $2 h_j$ 的直条, 所得 $B_i, C_i$ 仍是不含 $1/h_j$ 的 $1/\eta$ 多项式. 若沿抬起角移 $\nu_{\mathrm{far}}$ 步至同一角支远处共同主射线带并允许有界余步 $\nu_1, \nu_2$, 差商只左乘共同旋转 $\exp(\mathrm{i} e \nu_{\mathrm{far}}\theta)$ 并加有界个平移向量, 将直条表平移后同转该角度即保持全部局部条件.

