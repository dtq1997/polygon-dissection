# 旋转分区

## 1. 参数范围, 阶数选取与外框微调

本章处理正 $N$ 边形等分为 $K$ 份中公因数至少为三且非平凡组长的情形, 即固定整数

$$
a := \gcd(N, K) \geqslant 3, \qquad n := N / a \geqslant 3, \qquad m := K / a \geqslant 2,
$$

其中组长 $m$ 允许为奇数或偶数, 由最大公因数定义自动有 $\gcd(n, m) = 1$. 依赖 $(a, n, m)$ 的常数 $C > 0$ 与固定正下界 $c_* > 0$, 有限直线分片整值函数的等距推前, 可数实子域外一般测试点的逐点约定, 整份保向等距运动表, 旋转群 $G$ 与稠密平移群 $\Gamma$ 上的模 $G$ 差分及模 $m$ 整数商群, 参数尺度层级 ($A_e = 2m + 6$, $P_e$, $w = 6P_e + 20$, $H = 50w$, $50$ 的倍数 $B_e$, 大整数 $X$, $\eta = X^{-w}$, $\sigma = X^{-2P_e - 6}$, $h = X^{-H}$, $J = X^{B_e}$, $Z = \ln J$, $M = J\lceil\exp(Z^3)\rceil$, $L = \exp(Z^4)$), 基本域商群类公式 $[F] = (1 - R^{-1})[E_0]$, 局部代表调类, 归零及最终取二维开室闭包恢复闭多边形分割的步骤, 均统一援引 [总章](main.md).

在复平面 $\mathbb C$ 中置 $\delta := \pi / a$, $R := \exp(2\mathrm{i}\delta)$, $d := 2\sin\delta = |R - 1|$, 同时以 $R$ 表示绕原点逆时针转 $2\delta$ 的旋转. 对正整数阶数 $r$, 置步长角 $\theta := 2\pi / r$, $D := \exp(\mathrm{i}\theta)$. 对满足 $Q^a = 1$ 的每个转心 $Q$, 记绕 $Q$ 逆时针转 $\theta$ 的旋转为 $H_Q z := Q + D(z - Q)$, 记绕 $1$ 的主旋转为 $T := H_1$, 并统一采用主坐标

$$
z = 1 + \mathrm{i}\rho\exp(\mathrm{i}t),
$$

其中 $\rho := |z - 1| > 0$ 为主半径, 主角 $t \in (-\pi, \pi]$ 取满足 $z = 1 + \mathrm{i}\rho\exp(\mathrm{i}t)$ 的唯一角支, 即将 $z - 1$ 的辐角减去 $\pi / 2$ 后模 $2\pi$ 归入 $(-\pi, \pi]$ 的值, 由第 2 节切口射线位于域外知 $t$ 在基本域及各操作窗内连续. 在单重多边形基本域 $F$ 内, 每条相交的主旋转轨道按所属半径类的固定截线角 $t_c$ 分为正向 ($\epsilon = +1$, 角递增走向 $t_c$) 与逆向 ($\epsilon = -1$, 角递减走向 $t_c$) 两条半段, 本侧前进一步记为 $\tau := T^\epsilon$.

参数的确定必须遵循先固定几何再定离散阶数与外框微调的次序. 首先按第 2 节仅由 $(a, n, m)$ 确定基本域圆模型参数, 截线角 $t_c$, 全部互隔固定正距离的闭操作角窗, 截线双侧静态内窗参数 $\omega > 0$ 与其中较小的公共偏角子窗半宽 $\omega' \in (0, \omega)$, 缝过渡小常数 $\lambda > 0$ 以及特殊支撑小常数 $\varepsilon > 0$. 几何余量全部固定后, 再按 [有界的整数分解](integer.md) 选取有限辅助分圆数 $s$, 取为不整除 $2m$ 的若干不同奇素数之积且至少含一个素因子 $\ell \geqslant 5$, 使 $\varphi(s) / 2 \geqslant 5$, $2\pi m\varphi(s) / s < \omega' / 2$ (由此自动含至少两个不同奇素因子), 且对 $\xi := \exp(2\pi\mathrm{i}m / s)$ 有 $0 < 2 - \xi - \xi^{-1} < 1 / 256$. 固定整除 $s$ 的一个素数 $\ell \geqslant 5$, 随充分大的 $X$ 选取正整数指数 $a'$ 定义主旋转阶数

$$
r := s\left(\prod_{p \mid n} p^{v_p(N)}\right)\ell^{a'}, \qquad \ln r = Z^6 + O(1),
$$

其中 $v_p(N)$ 为素数 $p$ 整除 $N$ 的精确幂次. 由此立得三条算术性质. 第一, $s \mid r$, 且因 $s$ 至少有两个不同素因子, $r$ 至少有两种不同素因子, 故对 $M_c := D^m$ 按 [整数商与基本域的类](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L74-L91) 的素因子 Bézout 组合知 $1 - M_c$ 为 $\mathbb Z[D]$ 中的单位, $G := \langle H_Q^m \rangle$ 含全部 $H_Q$ ($Q^a = 1$) 且其平移子群恰为稠密群 $\Gamma := (1 - R)\mathbb Z[R, D]$. 第二, $s$ 的素因子与 $\ell$ 均不整除 $m$, 由 $\gcd(n, m) = 1$ 知 $n$ 的素因子亦不整除 $m$, 故 $\gcd(m, r) = 1$. 第三, 对任意素数 $p \mid N$, 若 $p \mid n$ 则 $v_p(r) \geqslant v_p(N)$, 若 $p \nmid n$ 则由 $N = an$ 有 $v_p(a) = v_p(N)$, 故 $N \mid \operatorname{lcm}(a, r)$, 单位根 $\exp(2\pi\mathrm{i} / N)$ 属于由 $R$ 与 $D$ 生成的乘法群从而落在环 $\mathbb Z[R, D]$ 内.

在第 2 节将中心定在原点 $0$, 主转心定在 $1$ 并定位好正 $N$ 边形外框的内切半径与旋转姿态之后, 利用 $2m\Gamma$ 在 $\mathbb C$ 中的稠密性, 对已定位的外框施一次以原点为中心且旋转角与伸缩比偏离恒等均小于 $\theta^2$ 的极小保向相似微调 (即复平面乘 $\kappa = 1 + O(\theta^2)$), 使其中一个顶点 $v_0$ 落入 $2m\Gamma$. 因 $\Gamma = (1 - R)\mathbb Z[R, D]$ 是 $\mathbb Z[R, D]$ 的理想且 $\exp(2\pi\mathrm{i} / N) \in \mathbb Z[R, D]$, 微调后外框的全部顶点 $v_k = \exp(2\pi\mathrm{i}k / N)v_0$ 均落在 $2m\Gamma$ 内. 于是标准 $R$ 基本扇区 $F_0$ 的每个中心三角形两腰经 $2m$ 等分所得步长向量皆属于 $\Gamma \subseteq G$, 沿两腰作 $2m$ 等分三角网将每个中心三角形分为两族同朝向平移等价小三角形, 片数分别为 $m(2m + 1)$ 与 $m(2m - 1)$, 对任意奇偶的 $m \geqslant 2$ 均为 $m$ 的倍数, 故 $[F_0] = 0$, 详细推导见 [整数商与基本域的类](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L74-L91). 进而任意多边形单重基本域 $F$ 满足 $[F] = (1 - R^{-1})[E_0]$, 其中 $E_0 := \sum_{j < a}\sum_{k = 1}^j R^k 1_{A_j}$, $A_j := R^{-j}(F \cap R^j F_0)$. 由于 $\theta = o(\eta^2)$, 这一次 $O(\theta^2)$ 的外框微调完全在第 2 节的严格余量容许范围之内, 最终由 [总章](main.md) 以逆相似变换将分割共轭回原正 $N$ 边形.

## 2. 单重基本域, 角窗条件与特殊支撑

### 2.1 径向漂移, 过渡缝与静态保护内窗

基本域边界与局部漂移的共用公式以 [基本域坐标与共用计算](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L92-L138) 为详细证明. 置 $c := \cos\delta$, 对平面点 $z$ 同时采用相对于转心 $1$ 与 $R$ 的极坐标 $w_+ := |z - 1|$, $w_- := |z - R|$, $t_+ := \operatorname{arg}(z - 1) - \pi / 2$, $t_- := \operatorname{arg}(R^{-1}z - 1) - \pi / 2$ 及中垂线过渡表示 $z = \exp(\mathrm{i}\delta)(c + \mathrm{i}v\exp(\mathrm{i}s))$ (此处局部弧参数 $s$ 与辅助分圆数无关), 满足

$$
v\exp(\mathrm{i}s) = w_+\exp\big(\mathrm{i}(t_+ - \delta)\big) - \frac{d}{2} = w_-\exp\big(\mathrm{i}(t_- + \delta)\big) + \frac{d}{2}.
$$

圆模型边界沿外框从左端点 $z_l := R^{-1}z_0$ 逆时针走至右端点 $z_0$, 接右缝从 $z_0$ 走至原点 $0$, 再沿右缝的 $R^{-1}$ 像 (左缝) 反向回到 $z_l$. 在主坐标 $z = 1 + \mathrm{i}\rho\exp(\mathrm{i}t)$ 下, 对 $Q = \exp(\mathrm{i}q)$ ($Q^a = 1$) 施一次 $H_Q$ 使 $(\rho, t)$ 增加 $\theta(B_Q(t), A_Q(\rho, t)) + O(\theta^2)$, 其中

$$
B_Q(t) := \cos t - \cos(q - t), \qquad A_Q(\rho, t) := 1 - \frac{\sin t + \sin(q - t)}{\rho}.
$$

第 3 节的格内入口配对要求在每侧每个半径段上存在早于本侧普通窗且保持固定正角间隔的时刻 $t$ (当 $h_* = 0$ 时可取入端 $t_e(\rho)$, 当 $h_* \neq 0$ 时取严格晚于入端的固定闭内窗), 转心 $Q$ ($Q^a = 1$) 及 $h_* \in m\mathbb Z$, 使得

$$
|B_Q(t)| \geqslant c_*\eta^2, \qquad \big|\epsilon\big(A_Q(\rho, t) - t'_e(\rho)B_Q(t)\big) - h_*\big| \leqslant C\eta, \qquad |h_*| \leqslant C.
$$

沿外框外法向角为 $\nu$ 的直线边写 $z = \exp(\mathrm{i}\nu)(P + \mathrm{i}y)$, 其中 $P$ 表示微调前外框的内切半径. 置 $Y := \sin\nu + y$, $Z_0 := P - \cos\nu > 0$, $\psi := \operatorname{atan2}(Z_0, Y)$, 则 $\rho^2 = Y^2 + Z_0^2$, $t_e = \nu - \psi$, $\rho\,\mathrm{d}\rho / \mathrm{d}y = Y$, $\rho t'_e = Z_0 / Y$, 对 $Q = R^k$ 与 $V := t + \psi$ 有 $A_Q - t'_e B_Q = 1 - 2\sin(k\delta)\cos(V - k\delta) / Y$. 右缝首段沿圆 $w_+ = A$ 走至 $s = -\lambda$, 第二段在 $[-\lambda, \lambda]$ 上对 $v$ 作线性插值接至圆 $w_- = B$, $A - B = d(1 + 2\lambda^2)$. 因 $-v' / (d\lambda)$ 在 $\lambda \to 0$ 时的下极限至少为 $5 / 4 > 1 / 2 + d / (4B)$, 过渡段上 $w_\pm$ 均严格递减且导数绝对值与 $d\lambda$ 同阶, 充当入端时 $|t'_e| \asymp 1 / (d\lambda)$, 在预定过渡闭内窗中取 $Q = R$ 使 $\epsilon(A_R - t'_e B_R)$ 严格单调且值域宽度超过 $3m$ (对包括 $m = 2$ 在内的一切 $m \geqslant 2$ 均可精确取到一致有界的 $h_* \in m\mathbb Z$). 恒距圆段在另一坐标充当入端时直接取该圆圆心 ($R$ 或 $R^{-1}$) 在 $t = t_e$ 处令 $h_* = 0$.

需注意字母 $P$ 的两处不同指代. 在本节外框方程及 2.3 节参数中 $P$ 表示正 $N$ 边形外框的内切半径, 而在对接 [预留路径与逐点补齐](paths.md) 与 [全部行的同时选取](matching.md) 时, 同一字母 $P$ 表示截线 $t_c$ 附近统一选定的辅助保护转心 $P = R^{-1}$ ($q = -2\delta$). 在每个半径类的截线 $t_c$ 前后, 双方半段对称留出充足的静态预装内窗, 取充分小的固定正数 $\omega > 0$ 使闭角区间 $[t_c - 3\omega, t_c + 3\omega]$ 整体含于该静态内窗之中并与两侧末窗隔开固定正距离. 随后先在开区间 $(-\omega, \omega)$ 内选取各半径类共用的同一个偏角, 使每个截线角 $t_c$ 加上该偏角后均避开全部非主转心 $Q \neq 1$ ($Q^a = 1$) 的有限个径向漂移零点 $B_Q(t) = 0$, 再在该偏角两侧取固定的较小半宽余量 $\omega' \in (0, \omega)$, 使该偏角的闭 $\omega'$ 邻域仍含于 $(-\omega, \omega)$ 内且平移至各 $t_c$ 后使一切非主转心的 $|B_Q|$ 保持固定正下界, 供第 1 节分圆平移方向族共轭使用. 至于保护转心 $P = R^{-1}$ 在整个截线工作窗上的非退化性质则在 2.2 与 2.3 节另行核验, 其径向漂移系数与导数为

$$
B_{R^{-1}}(t) = d\sin(t + \delta), \qquad B'_{R^{-1}}(t) = d\cos(t + \delta).
$$

在包含 $[t_c - 3\omega, t_c + 3\omega]$, 两侧 $m - 1$ 个末窗及两侧普通窗在内的整个截线工作角域上, 下文 2.2 与 2.3 节均保证 $B_{R^{-1}}(t)$ 与 $|B'_{R^{-1}}(t)|$ 有固定正下界. 其中 $B_{R^{-1}}(t) \neq 0$ 在 [预留路径与逐点补齐](paths.md) 中提供朝类内横截跨轨的单次旋转补偿步, 并在 [全部行的同时选取](matching.md) 中将同组不同角色推入不同主轨道, 而导数 $B'_{R^{-1}}(t) \neq 0$ 则保证改变采样时刻时一步辅助旋转的径向跨距随角度严格单调变化, 为同时选取表提供非退化的切变与相位传播.

### 2.2 一类半径参数与外框凹性端点

当 $a \geqslant 7$ 时仅设单一半径类 $(1, A)$, 详细计算见 [一类半径的情形](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L139-L164). 取 $B = 1$, $z_0 = 1 + \mathrm{i}A\exp(-\mathrm{i}\beta)$, $p := |z_0|$, $\alpha := \operatorname{arg} z_0$, 令外框以 $P = p$ 为内切半径且以 $z_0$ 为外法向角等于 $\alpha$ 的末边中点. 以 $\delta$ 为角单位, $a = 7$ 取 $\beta = 0.15\delta$, $a = 8$ 取 $\beta = 0.55\delta$, 两者均取截线 $t_c = 0.98\delta$, 正向普通与末窗取自 $(0.96\delta, 0.98\delta)$, 逆向普通与末窗取自 $(0.98\delta, 0.991\delta)$, 过渡正向入口窗取自 $(0.45\delta, 0.55\delta)$, 过渡逆向入口窗取自 $(0.991\delta, 0.995\delta)$. 当 $a \geqslant 9$ 时取 $\beta = 0.8\delta$, $t_c = 0.90\delta$, 上述四处开区间依次改为 $(0.85\delta, 0.90\delta)$, $(0.90\delta, 0.96\delta)$, $(0.3\delta, 0.5\delta)$ 与 $(0.97\delta, 0.99\delta)$. 实际只从各开区间内部固定互隔正距离的闭子窗而不共用端点. 圆模型中正向与逆向入端分别满足 $t_e \leqslant -\beta$ 与 $t_e \geqslant \delta - O(\lambda)$, 经第 1 节相似微调与 2.4 节量距折线化后虽按 2.4 节多出 $O(\theta^2 / \eta)$ 的端角误差, 从两侧实际入端走向 $t_c$ 仍严格保持入口位置, 普通窗, $m - 1$ 个分离末窗及包含 $[t_c - 3\omega, t_c + 3\omega]$ 的双侧静态内窗这一固定次序不变. 在该截线工作域上 $t + \delta \in (1.85\delta, 1.991\delta) \subset (0, \pi / 2)$, 故 $B_{R^{-1}}(t) \geqslant c_* > 0$ 且 $B'_{R^{-1}}(t) \geqslant c_* > 0$.

此处补足 $\lambda = 0$ ($A = 1 + d$) 极限下外框对任意给定 $n \geqslant 3$ 保持 $Y > 0$ 所需的凹性与端点 $\alpha, \delta$ 证明. 置 $l := \alpha - 2\delta$ 及单边半中心角 $\gamma := \pi / N = \delta / n \in (0, \delta / 3]$. 外框从首边中点 $z_l = R^{-1}z_0$ (外法向角 $l$, 半边上 $y \geqslant 0$) 逆时针经外法向角 $\nu = l + 2\gamma, \ldots, \alpha$ 的各边至 $z_0$ ($|y| \leqslant p\tan\gamma$). 只要 $0 < l < \alpha < \pi / 2$ 且 $\sin(l + 2\gamma) > p\tan\gamma$, 就有首半边 $Y \geqslant \sin l > 0$ 及其余边 $Y \geqslant \sin(l + 2\gamma) - p\tan\gamma > 0$.

由 $z_0 = (1 + A\sin\beta) + \mathrm{i}A\cos\beta$ 实虚部皆正知 $\alpha \in (0, \pi / 2)$. 对 $a \geqslant 9$, 记 $x := \sin\delta$, 由 $\sin(0.8\delta) \geqslant 0.8x$ 得 $\tan\alpha < (1 + 2x) / (1 + 0.8x(1 + 2x)) < 1.17 < \tan 0.87$ (交叉相乘后二次式 $1.872x^2 - 1.064x + 0.17$ 判别式为负而恒正), 故 $\alpha < 0.87 < \pi / 2$. 展开正弦差角式有

$$
p\sin l = p\sin(\alpha - 2\delta) = A\cos\beta\cos(2\delta) - (1 + A\sin\beta)\sin(2\delta) = A\cos(\beta + 2\delta) - \sin(2\delta).
$$

当 $a \geqslant 10$ 时 $2.8\delta < 0.882$, $\cos(2.8\delta) > 0.61$, 上式大于 $(1 + 2\sin\delta) \cdot 0.61 - 2\sin\delta = 0.61 - 0.78\sin\delta > 0$, 故 $l > 0$. 在满足 $l + 2\gamma_{\max} \leqslant \alpha < \pi / 2$ 与 $\gamma_{\max} < \pi / 2$ 的闭区间 $[0, \gamma_{\max}]$ 上考察差函数 $\Delta_a(\gamma) := \sin(l + 2\gamma) - p\tan\gamma$, 其二阶导数

$$
\Delta''_a(\gamma) = -4\sin(l + 2\gamma) - \frac{2p\sin\gamma}{\cos^3\gamma} < 0
$$

在 $(0, \gamma_{\max}]$ 上恒负, 故 $\Delta_a$ 严格凹. 因左端点 $\Delta_a(0) = \sin l > 0$, 只需检验右端点 $\Delta_a(\gamma_{\max}) > 0$. 对 $a \geqslant 10$ 取右端点 $\gamma_{\max} = \delta$, 此时正弦自变量达端点 $l + 2\delta = \alpha$, 正切自变量达端点 $\delta$, 利用 $p\sin\alpha = A\cos\beta$ 与 $p^2 = A^2 + 1 + 2A\sin\beta$, 不等式 $\sin\alpha > p\tan\delta$ 同乘 $p / A$ 即等价于 $(A + 1 / A + 2\sin\beta)\tan\delta < \cos\beta$. 由 $1 < A < 1.63$ 及 $u + 1 / u$ 在 $[1, \infty)$ 上递增, 左端小于 $(1.63 + 1 / 1.63 + 0.504) \times 0.327 < 0.91 < \cos\beta$, 故 $\Delta_a(\delta) > 0$. 对 $a = 9$ 取 $\gamma_{\max} = \delta / 2$ (对应自变量 $\alpha - \delta$ 与 $\delta / 2$), 交错级数外包给出 $2.182 < p < 2.184$, $0.136 < l < 0.138$ 及 $\sin(l + \delta) > 0.46 > p\tan(\delta / 2)$. 对 $a = 7, 8$ 同样取 $\gamma_{\max} = \delta / 2$, 由 2.3 节脚本直接核验 $0 < l < \alpha < \pi / 2$ 与 $\Delta_a(\delta / 2) > 0$. 由凹性知对一切给定的 $n \geqslant 3$ ($\gamma \leqslant \delta / 3$), 其余各面 $\nu \geqslant l + 2\gamma$ 均满足 $\sin(l + 2\gamma) > p\tan\gamma$ 从而 $Y = y + \sin\nu > 0$, 而首面 $\nu = l > 0$ 本身有 $y \geqslant 0$ 故亦满足 $Y = y + \sin\nu \geqslant \sin l > 0$, 由此主半径与入端角沿全外框严格递增, 主半径从 $\rho_l > 1$ 增至 $A$, 圆模型入端角落在 $(-\pi / 2, -\beta]$ 内.

至于右缝位于框内以及外框存在满足 2.1 节条件的漂移内点根, 则另由 [右缝下降与外框漂移根](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L159-L163) 及 2.3 节区间脚本分别给出. 右缝外段 ($w_+ = A$) 上 $w_-^2$ 严格递减, 插值过渡后沿内段 ($w_- = 1$) 直至原点 $w_+^2$ 严格递减, 整条右缝到原点的距离随辐角增大而严格下降. 其对辐角的对数下降率在外段以 $\cos\delta / (1 + 3\sin\delta)$ 为 $\lambda \to 0$ 极限下界 ($a \geqslant 9$ 时大于 $0.45 > \tan\delta$, $a = 7, 8$ 时大于 $0.39 > \tan(\delta / 2)$), 在内段以 $\cos\delta / (1 + \sin\delta) > 0.62$ 为下界且过渡段亦趋于此值, 处处严格大于外框的 $\tan\gamma$ 上界, 故整条缝除端点外均在框内且在小 $\lambda > 0$ 下保持. 外框漂移内点根在 $a \geqslant 9$ 时令 $V$ 从 $\nu$ 增加 $1.65\delta$, 利用已证的 $Y > 0$, $p\tan\gamma < \sin\alpha < 1$ 及 $V \leqslant \alpha + 1.65\delta < 1.4475 < \pi / 2$, 知 $Y_1 := Y - \sin V$ 从 $y$ 严格递减且落在 $(-1, 1)$ 内, 零漂移支 $q := V + \pi - \arcsin Y_1 \in (0, 2\pi)$ 满足 $\mathrm{d}q / \mathrm{d}V \geqslant 1 + \cos V$, 总增量除以 $\delta$ 超过 $2.1$ 从而必含偶倍数内点 $q = 2k\delta$, 又因 $\rho \geqslant 1$ 与 $t \leqslant 0.85\delta$ 排除 $\rho = 2\sin t$ 故 $B_{R^k} \neq 0$, 由紧性留出正余量. 当 $a = 7, 8$ 时外框内点根与横截余量由 2.3 节区间脚本在 $n \geqslant 2$ 母盒上给出.

### 2.3 两类半径分段缝与区间外包范围

当 $3 \leqslant a \leqslant 6$ 时, 在分界量距 $W$ 处划分为低类 $(B, W)$ (截线 $C_0 > \delta$) 与高类 $(W, A)$ (截线 $C_1 < \delta$), 详细构造见 [两类半径的情形](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L165-L232). 以弧度计, 四组参数分别取为 $a = 3$ 时 $(P, W, C_0) = (1.7, 2, 1.245)$, $a = 4$ 时 $(1.7, 1.72, 0.965)$, $a = 5$ 时 $(1.907, 1.72, 0.85)$, $a = 6$ 时 $(1.85, 1.47, 0.75)$, 另取 $X_0 = 1.26$, $z_l = P + \mathrm{i}\eta$, $z_0 = R z_l$, $A = |z_0 - 1|$, $B = A - d(1 + 2\lambda^2)$. 右缝按行进顺序分为五段闭合, 第一段自 $z_0$ 沿 $w_+ = A$ 走至 $s = -\lambda$, 第二段在 $s \in [-\lambda, \lambda]$ 上对 $v$ 线性插值接至 $w_- = B$, 第三段沿 $w_- = B$ 递增 $t_-$ 至 $w_+ = X_0$, 第四段沿 $w_+ = X_0$ 递增 $t_+$ 至 $w_- = 1$, 第五段沿 $w_- = 1$ 递增 $t_-$ 直至原点 $0$ (左缝为其 $R^{-1}$ 像并沿用同一段号). 记过渡段两端半径为 $b_* := w_-(-\lambda)$ 与 $a_* := w_+(\lambda)$, 左端点主半径为 $\rho_l := |z_l - 1|$, 开启小 $\lambda > 0$ 与更小的 $\eta > 0$ 后满足严格次序 $0 < B < b_* < \rho_l < 1 < X_0 < W < a_* < A$ 与 $W > d$. 给定任意 $n \geqslant 3$ 后, 先在保持严格余量的邻域内微调 $W$ 以避开外框的有限个极限顶点半径.

尽管 $n \geqslant 3$ 有无穷多种取值, 给定 $n$ 的外框各边点 $(\nu, y)$ 却一致落入同一个与 $n$ 无关的紧闭母盒之内. 事实上, 在 $\eta = 0$ 极限下外框跨越法向角范围 $0 \leqslant \nu \leqslant 2\delta$ ($a = 7, 8$ 为 $v = \nu - \alpha \in [-2\delta, 0]$), 两端半边满足 $y$ 单侧保号且 $|y| \leqslant P\tan\gamma$, 中间各整边满足外法向角距两端至少 $2\gamma$, 从而 $|y| \leqslant P\tan\gamma$ 自动蕴含 $-P\tan(\nu / 2) \leqslant y \leqslant P\tan((2\delta - \nu) / 2)$ (对 $a = 7, 8$ 为 $-p\tan((2\delta + v) / 2) \leqslant y \leqslant p\tan(-v / 2)$), 结合 $n \geqslant 3$ 给出的 $|y| \leqslant P\tan(\delta / 3)$ ($a = 7, 8$ 放宽至 $n \geqslant 2$ 即 $|y| \leqslant p\tan(\delta / 2)$), 任意 $n \geqslant 3$ 的外框均被该固定紧闭母盒包含. 同一提交下的三个 $10^{-18}$ 有理区间外包脚本各自完成如下有限范围的严格校验.

* [angle_box.py](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd/checks/angle_box.py) 对 $a = 7, 8$ ($n \geqslant 2$ 母盒, 分别访问 147 与 95 个节点) 检验外框上存在 $1 \leqslant k < a$ 使零漂移根早于 $0.96\delta$ 且晚于入端.
* [stairs_box.py](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd/checks/stairs_box.py) 对 $3 \leqslant a \leqslant 6$ 在 $\eta = \lambda = 0$ 极限下先于 $n \geqslant 3$ 外框母盒 (附加必要截取 $Y \geqslant 0$, 因极限首边 $y \geqslant 0$, 后续各边由 $P < 2\cos^2(\delta / 3)$ 给出 $P\tan\gamma < \sin(2\gamma)$ 并结合 $P\tan(\delta / 3) < \sin(2\delta)$ 保证 $Y > 0$, 且 $0 \leqslant Y \leqslant 1 + P\tan(\delta / 3) < 3$, 依次访问 1109, 185, 97, 91 个节点) 上检验恒有 $Y < d$, 置 $\chi := \arctan(Y / Z_0)$, 记外框针对转心 $R$ 与 $R^{-1}$ 的两支零漂移根为 $t_\pm := \chi \pm (\delta - \arcsin(Y / d))$ (此处 $t_\pm$ 仅指外框漂移根而不指缝的角变量), 检验母盒上至少满足第一支 $t_+ < C_0 - 0.009$ 或第二支 $Y > 0$ 与 $t_e < t_- < C_0 - 0.009$ (采用第二支的闭盒上由 $\chi, \arcsin(Y / d) \in (0, \pi / 2)$ 自动保证 $t_- + \delta \in (0, \pi)$ 与端点有正间隔), 继而利用关于 $w_+$ 的凹性在端点 $(B, X_0)$, $(B, W)$, $(1, 1)$, $(1, X_0)$ 检验右缝第三段低类及第五段满足 $t_+ > C_0$, 以覆盖 $[B, 1]$ 的 200 个闭区间检验第四段满足 $t_- > C_0$, 并核实极限端点严格次序 $0 < B < P - 1 < 1 < X_0 < W < A$ 与 $W > d$ (而 $B < b_*$ 与 $a_* < A$ 由开启 $\lambda > 0$ 后过渡段上 $w_\pm$ 的严格递减性给出, 高类第三段 $t_+ \geqslant \delta$ 则直接由第三段所取反余弦角支给出).
* [c3_margins.py](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd/checks/c3_margins.py) 补核 2.2 节尾部常数余量, 并对 $3 \leqslant a \leqslant 6$ 检验 $X_0^2 - (d^2(1 - B) + B^2)$ 在 $a = 3, 4, 5, 6$ 下依次大于 $0.08, 0.39, 0.68, 0.82$ (结合另一端 $w_- = 1$ 处 $X_0^2 > 1$ 及 $d^2(1 - w_-) + w_-^2$ 关于 $w_- \in [B, 1]$ 的凸性, 推出第三, 四段 $w_+ \geqslant X_0$ 处恒有 $w_+^2 > d^2(1 - w_-) + w_-^2$, 即 $t_- < \pi / 2$), 检验第四段位于内切圆内所需的 $1 + X_0^2 < P^2$ 以及第四段不经细分的二次配方与单调性余量, 同时确认 $a = 3$ 时 $X_0 + 1 < d^2$ (至于 $a = 3$ 时全缝除原点外由 $w_- \leqslant 1$ 与 $-\pi / 2 < t_- < \pi / 2$ 使 $R^{-1}z$ 实虚部皆正从而落在宽 $\pi / 2 < 2\delta$ 的开象限以保证不同旋转像无交, 由 2.3 节对应几何论证直接给出).

采用外框第一支时固定 $Q = R$, 在 $t_+$ 公式中将 $\arcsin$ 内的 $Y / d$ 换为 $(1 - b)Y / d$, 分别取 $b = 8\eta$ 与 $16\eta$ 并择其中离 $\delta$ 较远者, 确保扰动根严格晚于入端且 $|B_R| \geqslant c_*\eta$. 高类一律采用第一支, 因 $(1 - 16\eta)W > d$ 且 $Y$ 有正下界, 根比 $\delta$ 小一个固定正常数, 据此将高类截线 $C_1 < \delta$ 固定在充分靠近 $\delta$ 的左侧, 将高类逆向过渡入口闭子窗取在 $(C_1, \delta)$ 内, 低类正向过渡入口闭子窗取在 $(0, \delta)$ 内 (低类正向普通窗与末窗置于 $\delta$ 与 $C_0$ 之间), 并在 $C_0$ 与 $C_1$ 两侧留出容纳 $[t_c - 3\omega, t_c + 3\omega]$ 的静态内窗及分离的末窗和普通窗. 对保护转心 $P = R^{-1}$, 低类 $C_0 + \delta$ 在四种 $a$ 下均与 $0, \pi / 2, \pi$ 有固定正距离, 取 $C_0$ 两侧各工作窗充分靠近 $C_0$ 即保持正间隔. 高类各工作窗亦取得充分靠近 $C_1$ 且严格位于 $\delta$ 左侧, 当 $a \in \{4, 5, 6\}$ 时因 $2\delta \leqslant \pi / 2$ 有 $0 < t + \delta \leqslant \pi / 2 - c_*$, 当 $a = 3$ 时因 $C_1$ 充分靠近 $\delta = \pi / 3$ 恰使 $t + \delta$ 位于 $\pi / 2$ 右侧并满足 $\pi / 2 + c_* \leqslant t + \delta < 2\pi / 3$, 故所有情形下 $B_{R^{-1}}(t)$ 与 $|B'_{R^{-1}}(t)|$ 在截线工作窗上均有固定正下界.

### 2.4 内接正多边形量距折线化与参数开启

折线化与单重轨道覆盖以 [折线边界与单重覆盖](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L233-L272) 为详细证明. 此处须区分两支不同的多边形量距取法. 镜轴反射支为配合反射轴采用单位圆的外切正多边形量距, 而本支为使左右两条末段缝在原点 $0 = 1 + (-1)$ 精确闭合 (且兼容偶 $m$ 时 $r$ 为奇数的非中心对称情形), 采用以 $-1$ 为一个顶点且外接圆半径为 $1$ 的内接正 $r$ 边形作为单位球的正齐次量距 $\rho_r$. 在外法向角为 $\beta'$ 的扇面上

$$
\rho_r(u) := |u|\frac{\cos(\operatorname{arg} u - \beta')}{\cos(\theta / 2)}, \qquad \rho_r(Du) = \rho_r(u), \qquad \rho_r(-1) = 1.
$$

在有界工作环带内 $\rho_r(u) = |u| + O(\theta^2)$, 各扇面内单侧一阶导数与欧氏距离导数仅差 $O(\theta)$.

统一记过渡段两端的半径分界为 $b_* := w_-(-\lambda)$ 与 $a_* := w_+(\lambda)$, 左端点主半径为 $\rho_l := |z_l - 1|$, 其中一类 ($a \geqslant 7$) 取 $z_l = R^{-1}z_0$ 且圆模型不依赖 $\eta$, 两类 ($3 \leqslant a \leqslant 6$) 取 $z_l = P + \mathrm{i}\eta$ 与 $z_0 = R z_l$. 在 $\eta = \lambda = 0$ 极限处有 $b_* = B$ 与 $a_* = A$, 过渡段缩为两圆切触点, 两类情形的极限端点关系并非全部严格, 外框第一支在未开双扰动时于端处亦可能等于入端角或使 $B_R = 0$. 从圆模型极限到实际多边形基本域 $F$ 分三步开启参数. 第一步依据 $\eta = \lambda = 0$ 极限下已确立的截线与入端角序分离及恒距段内含余量, 先固定全部操作闭子窗与 $\omega, \omega'$ (两类情形同时微调固定类界 $W$ 以避开极限顶点半径), 随即在 $\eta = 0$ 下开启充分小的固定常数 $\lambda > 0$, 将切触点展开为 $s \in [-\lambda, \lambda]$ 上 $w_\pm$ 严格递减的过渡段并定出 $|t'_e| \asymp 1 / (d\lambda)$ 使过渡入口闭窗漂移值域宽度超过 $3m$, 此时一类已满足严格次序 $1 = B < b_* < \rho_l < a_* < A$, 两类在 $\eta = 0$ 下满足 $0 < B < b_* < P - 1 < 1 < X_0 < W < a_* < A$. 第二步对固定的 $\lambda > 0$ 取充分大的 $X$ 开启 $\eta = X^{-w}$, 一类圆模型保持不变, 仅在两类情形由 $z_l = P + \mathrm{i}\eta$ 使外框首边满足 $Y \geqslant \eta$, 确立两类完整严格次序 $B < b_* < \rho_l < 1 < X_0 < W < a_* < A$, 并开启两类外框第一支双扰动 $b \in \{8\eta, 16\eta\}$ 使择优根严格晚于入端且 $|B_R| \geqslant c_*\eta$.

第三步利用 $\theta = o(\eta^2)$, 先对外框施第 1 节的 $O(\theta^2)$ 相似微调并在微调后末边上重取 $\rho_r(z - 1) = A$ 的起点 (位移 $O(\theta^2)$), 将各恒距圆段按扇面半径乘以 $\cos(\theta / 2) / \cos(\operatorname{arg} u - \beta')$ 改为恒多边形量距折线, 相邻两恒量距段在原交点小邻域内由另一量距单侧导数同号且有固定正下界定出位移 $O(\theta^2)$ 的唯一新交点, 过渡段在 $s = \pm\lambda$ 重取横截端值后插值并按步长 $\asymp \theta$ 等分连弦. 将 $b_*, \rho_l, a_*$ 改用折线端点的实际多边形量距后, 一类的 $1 = B < \rho_l$ (含 $1 = B < b_* < \rho_l < a_* < A$) 与两类的 $B < b_* < \rho_l < 1 < X_0 < W < a_* < A$ 严格次序均保持不变. 对各分支内部而言, 光滑圆模型分支满足 $|t'_e| \leqslant C\eta^{-1}$ 与 $|t''_e| \leqslant C\eta^{-3}$, 折线分支按原参数比较量距仅差 $O(\theta^2)$ 且非恒量距单侧导数绝对值至少为 $c_*\eta$ (两类首边折线化后仍有 $Y \geqslant \eta / 2$), 故在同一主量距值 $w_+$ 处 (必要时将光滑分支沿量距单侧光滑延拓 $O_m(\theta)$, 不跨越端点跳跃求导且不用折线拐角二阶导数), 实际端角与圆模型端角之差至多为 $C\theta^2 / \eta = o(\eta)$.

由此折线缝围成简单多边形单重基本域 $F$. 沿 $\partial F$ 的正定向考察多边形主量距 $w_+ = \rho_r(z - 1)$, 一类情形的增支 (正向入口) 依次由左缝过渡段 $(1, b_*)$, 左缝外段 $(b_*, \rho_l)$ 与外框 $(\rho_l, A)$ 单重覆盖 $(1, A)$, 减支 (逆向入口) 依次由右缝内段 $(1, a_*)$ 与右缝过渡段 $(a_*, A)$ 单重覆盖 $(1, A)$. 两类情形的增支依次由左缝第二段 $(B, b_*)$, 左缝第一段 $(b_*, \rho_l)$ 与外框 $(\rho_l, A)$ 单重覆盖 $(B, A)$, 减支依次由左缝第四段 $(B, 1)$, 右缝第五段 $(1, X_0)$, 右缝第三段 $(X_0, a_*)$ (在 $W$ 处分属低高两类) 与右缝第二段 $(a_*, A)$ 单重覆盖 $(B, A)$, 详细入端对应及切口射线 $t = \pm\pi$ 位于域外的核验见 [增减支入端覆盖与切口分离](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L261-L266). 除去有限条临界折线与截线后, 每条相交的 $T$ 轨道保持 $w_+$ 不变且每步将主角 $t$ 增 $\theta$, 在一周 $r$ 步内仅单重连续穿过 $F$ 一次, 正逆两条半段各自的轨道点数均至少为 $c_* / \theta$, 到主转心 $1$ 的欧氏距离一致不低于固定正数 $\rho_{\min} > 0$.

### 2.5 特殊支撑的位置, 同余编号与类增量

事先预留的特殊开片构造以 [事先留出的特殊开片](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L273-L311) 为详细证明. 第一组跨 $R$ 特殊组对所有 $a \geqslant 3$ 均设. 在 $\zeta = 1 + \mathrm{i}\rho\exp(\mathrm{i}t)$ 中取 $t = \delta + \varepsilon$, 圆半径 $\rho = B + \nu_0\theta / 2$ (换为实际多边形量距仅差 $O(\theta^2)$, 不改变任何一阶严格余量), 其中 $\nu_0 := d\sin\varepsilon$, 先于 $X$ 固定充分小的 $\varepsilon > 0$ 使 $m\nu_0 < \frac{1}{2}d\sin(2\delta + \varepsilon)$, 一类时取 $\varepsilon < 0.01\delta$, 两类时另取 $\delta + \varepsilon$ 早于低类正向普通窗. 核验 $\zeta$ 位于 $F$ 内及其角序位置如下. 一类时 $B = 1$, 当 $\rho \downarrow 1$ 时左入口位于左缝过渡段 (入端角小于 $\delta$), 右出口位于右缝内段末端且出口主角趋于 $\pi / 2$, 因 $\delta < \delta + \varepsilon < \pi / 2$ 且一类截线及逆向普通窗与末窗全部严格小于 $\delta$, 故 $\zeta$ 落在 $F$ 的逆向半段内, 在逆向角递减行进次序中严格处于逆向普通窗与逆向末窗之前. 两类时当 $\rho \downarrow B$ 时该层两端分别为左缝第二段 (正向入端角为左缝第二段对应的 $t_- = -\delta + O(\lambda) < \delta$, 见第 2.1 节过渡段公式) 与左缝第四段 (出口主角大于 $C_0 > \delta$), 因 2.3 节已将低类正向普通窗与末窗置于 $\delta$ 与 $C_0$ 之间且 $\delta + \varepsilon$ 早于低类正向普通窗, 故 $\zeta$ 落在 $F$ 的低类正向半段内, 在正向角递增行进次序中严格处于低类正向普通窗与末窗之前.

为在选定同余编号的同时确保旋转步横截, 对 $0 \leqslant j < m$ 考察候选首点序列 $x_j := R T^j\zeta$. 由 $R - 1 = \mathrm{i}d\exp(\mathrm{i}\delta)$ 有 $|x_j - 1|\sin(t_+(x_j) - 2\delta) = \rho\sin(\delta + \varepsilon + j\theta) - d\sin\delta$. 在固定小 $\lambda > 0$ 后, 先令 $X \to \infty$ (此时 $\theta \to 0$ 且 $\eta \to 0$, $B$ 取 $\eta = 0$ 极限 $B|_{\eta = 0}$), 再令 $\varepsilon \downarrow 0$, 右端对 $0 \leqslant j < m$ 一致趋于 $(B|_{\eta = 0} - d)\sin\delta \neq 0$ (一类有 $B|_{\eta = 0} = 1 > d$, 两类有 $B|_{\eta = 0} < P - 1 < 1 \leqslant d$), 故可先固定同一个小 $\varepsilon > 0$, 再对充分大的 $X$ 使全部 $0 \leqslant j < m$ 一致满足 $|B_{R^2}(t_+(x_j))| \geqslant c_* > 0$. 必要时在半径 $\theta^2$ 邻域内微调 $\zeta$ 避开有限条边界与截线在有限步运动下的原像后, 折回像 $R^{-1}x_j = T^j\zeta$ ($0 \leqslant j < m$) 是同一半段上的连续 $m$ 个轨道点, 从该半段真实首点以 $0$ 起算的编号依次相差 $\pm 1$, 故恰有一个下标 $j$ 使其真实入口编号 $p_0$ 满足 $p_0 \equiv 0 \pmod m$. 候选点 $x_j$ 仅用于定出这一唯一的 $j$, 选定后即令首点 $x := x_j$, 只对这一个 $x$ 生成跨 $R$ 组在 $F$ 内的 $m$ 个真正物理成员, 即唯一折回首项 $R^{-1}x = T^j\zeta$ (编号 $p_0 \equiv 0 \pmod m$) 与 $m - 1$ 个未折回项 $H_{R^2}^k x$ ($1 \leqslant k < m$).

考察未折回成员 $H_{R^2}^k x$ ($1 \leqslant k < m$) 的首带归属与轨道分离性. 在转换坐标 $R^{-1}z$ (即 $\zeta$ 所在坐标, 其相对 $1$ 的量距即原坐标的 $w_-$) 下, $H_{R^2}$ 化为绕 $R$ 的旋转 $H_R$, 故第 $k \geqslant 1$ 项满足 $w_-(H_{R^2}^k x) - B = -(k - 1 / 2)\nu_0\theta + O_m(\theta^2) < 0$, 因该处右缝横截且 $F$ 局部在 $w_- < B$ 一侧, 这 $m - 1$ 项均在 $F$ 内. 对其再施一次原坐标正向主旋转 $T$, 在转换坐标 $R^{-1}z$ 下即施 $H_{R^{-1}}$, 使缝量距 $w_-$ 增加 $d\sin(2\delta + \varepsilon)\theta + O_m(\theta^2)$, 由 $(k - 1 / 2)\nu_0 < m\nu_0 < \frac{1}{2}d\sin(2\delta + \varepsilon)$ 得

$$
w_-\big(T H_{R^2}^k x\big) - B = \left[d\sin(2\delta + \varepsilon) - \left(k - \frac{1}{2}\right)\nu_0\right]\theta + O_m(\theta^2) > \frac{1}{2}d\sin(2\delta + \varepsilon)\theta + O_m(\theta^2) > 0,
$$

即施 $T$ 后离开 $F$, 故第 $1, \ldots, m - 1$ 项全部精确落在 $F$ 的逆向真实首带内, 真实入口编号全为 $0$. 这 $m$ 个真正成员之间的主轨道分离来自两项不同理由. 第一, 未折回的 $m - 1$ 项 $\{H_{R^2}^k x\}$ ($1 \leqslant k < m$) 由同一个已选定首点 $x$ 连续施 $H_{R^2}$ 产生, 因 $|B_{R^2}(t_+(x))| \geqslant c_* > 0$, 它们的主量距按同一单调方向逐步变化, 彼此至少相隔 $c_*\theta$. 第二, 在先令 $X \to \infty$ 再令 $\varepsilon \downarrow 0$ 的极限下, 唯一折回首项 $R^{-1}x = T^j\zeta$ 的主半径平方趋于 $(B|_{\eta = 0})^2$, 而全部未折回项 $H_{R^2}^k x$ ($1 \leqslant k < m$) 的主半径平方一致趋于 $d^2 + (B|_{\eta = 0})^2 + 2d B|_{\eta = 0}\cos(2\delta)$, 该极限值在一类时严格落在 $(1, A^2)$ 内 (大于折回首项的极限 $1$), 在两类时严格落在 $(X_0^2, W^2)$ 内 (既保证连同折回首项全部落在低类 $F_{\mathrm{lo}}$, 又与折回首项的极限 $(B|_{\eta = 0})^2 < 1 < X_0^2$ 隔开), 故未折回各项与唯一折回首项的主量距相隔固定正常数.

当 $3 \leqslant a \leqslant 6$ 时增设跨 $W$ 特殊组. 在右缝第三段 ($w_- = B$) 与主量距 $w_+ = W$ 交点处有 $b := -B_R(t_+) = d\sin(t_+ - \delta) \geqslant c_* > 0$. 取主量距 $W - b\theta / 2$ 处的逆向真实首带角中点施无折回连续旋转 $H_R^{-k}$ ($0 \leqslant k < m$). 该首带角中点严格位于右缝第三段界线内侧, 其实际缝量距 $w_- = \rho_r(R^{-1}z - 1)$ 严格小于 $B$ 且距 $B$ 有 $\theta$ 阶正余量 (施一次 $T$ 后则大于 $B$ 且距 $B$ 亦有 $\theta$ 阶正余量). 因 $R^{-1}(H_R^{-k}z - R) = D^{-k}(R^{-1}z - 1)$ 且 $\rho_r(D^{-k}u) = \rho_r(u)$, $H_R^{-k}$ 精确保持该点自身的实际多边形缝量距 $w_-$ 不变, 与 $T$ 交换一步又仅差 $O_m(\theta^2)$, 故全部 $m$ 个像均留在逆向真实首带内, 真实入口编号全为 $0$. 它们的主量距相对 $W$ 依次为 $(k - 1 / 2)b\theta + O_m(\theta^2)$, 即 $k = 0$ 一项在低类 $F_{\mathrm{lo}}$, $1 \leqslant k < m$ 共 $m - 1$ 项在高类 $F_{\mathrm{hi}}$, 与跨 $R$ 组的主量距范围间隔固定正常数从而主轨道完全分离.

围绕两特殊组折回前的首点分别取直径不超过 $\theta^2$ 的小开方片, 待第 3 节的入口粗段, 径向块及全部相关折回划分确定后, 再将开方片共同缩小为 $U_R$ (及两类时的 $U_W$), 使片上各成员在入口与折回反查下均具有单一固定的离散地址 (供第 3 节反查剔除使用, 此时尚不选取改类子片 $E_R, E_W$), 所属侧, 半径类, 真实入口编号 ($p_0$ 或 $0$), 名义长度 $L_y$ 和折回步数均恒定, 且所有特殊成员占据的整条主旋转轨道两两不交. 在每条含有特殊成员的主轨道上, 仅含该特殊位置的那一侧半行强制不进入第 3 节入口配对与前段普通匹配, 而同一主轨道位于截线对侧的另一半行仍与本侧共用该轨道的预装切口 (承受反号位移) 并完全按普通半行规则参组. 待末次表冻结后, 在选定小室内按 [总章](main.md) 取多边形子片 $E_R \subseteq U_R$ 使 $[E_R] = -[E_0]$ (两类时另取 $E_W \subseteq U_W$ 使 $[E_W] = -[F_{\mathrm{hi}}]$), 切换回编号 $p_0$ 或 $0$ 成组. 跨 $R$ 组在一类 $F$ 或两类低类 $F_{\mathrm{lo}}$ 中取走的商群类增量恰为

$$
[R^{-1}E_R] + \sum_{k=1}^{m-1} [H_{R^2}^k E_R] = -(1 - R^{-1})[E_R] = (1 - R^{-1})[E_0] = [F],
$$

两类时跨 $W$ 组又从低类取走 $[E_W]$ 并从高类取走 $(m - 1)[E_W] = -[E_W]$, 使低高两类剩余末点空位的总商群类分别归零

$$
[F_{\mathrm{lo}}] - [F] - [E_W] = 0, \qquad [F_{\mathrm{hi}}] - \big(-[E_W]\big) = [F_{\mathrm{hi}}] + [E_W] = 0.
$$

后续释放伙伴并入根格空位, 有界流分解, 路径补齐及闭包还原分别由 [总章](main.md), [有界的整数分解](integer.md) 与 [预留路径与逐点补齐](paths.md) 统一完成.

## 3. 格内入口配对, 缺损边界与共键读数

### 3.1 前缀递归与真实首点配对

本节只建立入口阶段的同余配对及其向 [全部行的同时选取](matching.md) 交付的精确接口, 详细推导见 [实际前缀与入口实施](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L536-L588). 先固定配对地址 (含侧 $\epsilon$, 半径类, 入口分支, 粗段, 径向块, 起始步数及目标次数 $b \in \{0, \ldots, m - 1\}$), 设不同地址与不同角色 $k \in \{0, \ldots, m - 1\}$ 的初始代表域两两不交, 固定地址下角色 $k$ 的初始域为 $B_k U$ ($B_0 = 1$), 第 $i$ 步 ($0 \leqslant i < b$) 的映射 $F_{i, k}$ ($F_{0, k} = B_k$) 满足 $B_k^{-1} F_{i, k} x = x + \Delta_{i, k}$, 其中 $\Delta_{i, 0} = 0$ 且平移模长 $|\Delta_{i, k}| \leqslant 2ik\theta^2$. 在角色 $0$ 坐标中递归定义

$$
U_{0, k} := U, \qquad P_i := \bigcap_{l=0}^{m-1} (U_{i, l} - \Delta_{i, l}), \qquad U_{i+1, k} := P_i + \Delta_{i, k},
$$

第 $i$ 步仅对 $x \in P_i$ 取组 $\{F_{i, k} x\}$ (含 $l = 0$ 自身检验). 由归纳单调链 $U_{i+1, k} \subseteq U_{i, k} \subseteq U$, 代表 $z = B_k t$ ($t \in U$) 被第 $i$ 步访问当且仅当唯一共同参数 $x = t - \Delta_{i, k} \in P_i$ 即 $t \in U_{i+1, k}$, 故每个代表实际参组步数必为从 $0$ 起算的连续前缀, 长度记为 $e \in \{0, \ldots, b\}$. 若 $t \in U \setminus U_{b, k}$, 在同一地址内沿失败角色逐层作固定平移反查至多 $b \leqslant m - 1$ 层即走出 $U$ 外, 累计平移偏移不超过 $\sum_{j < m - 1} 4jm\theta^2 \leqslant 4m^3\theta^2$, 故失败点必落在 $\partial U$ 的有限个固定平移原像构成的 $4m^3\theta^2$ 窄邻带内. 当 $m = 2$ 时 $b \in \{0, 1\}$, 仅需 $i = 0$ 一步, 因 $\Delta_{0, k} = 0$ 有 $P_0 = U$ 且 $U_{1, k} = U$, 前缀递归在 $U$ 内无任何边界损耗.

按 [入口实施](https://github.com/dtq1997/polygon-dissection/blob/263af70e9544ce65e439f0a3fdca2ec16bc64b72/proofs/uniform-gcd-short.md#L551-L588) 将上述递归置于真实首带. 各侧按自身的实际几何分支与类界 $W$ 切开 (因 $\lambda$ 固定且 $W$ 避开极限顶点, 各分支极限端点量距互异, 一类左缝外段终点与外框起点重合于 $z_l$), 再按实际多边形主量距 $w_+ = \rho_r(z - 1)$ 等分为宽度 $d_e \asymp \eta^{10}$ 的粗段. 只需在每个粗段的实际量距中点选定一次分支以定出整段共用的 $Q, h_* \in m\mathbb Z$ 及圆整步数 $j \in m\mathbb Z_{\geqslant 0}$, 无需按 2.3 节区间脚本的盒边另切粗段. 事实上, 在 $3 \leqslant a \leqslant 6$ 的外框分支上, 粗段中点距分支端点的量距至少为 $c_*\eta^{10} \gg \theta^2$, 可用中点量距回到微调前圆模型的同一直线边选支. 与 $\eta = 0$ 母盒相比, 首边收短为 $Y \geqslant \eta / 2$, 末边微调新增的 $0 < y \leqslant \eta$ 小段满足 $\rho > W$ 且 $Y / d < 1$, 直接适用高类第一支. 第一支取 2.3 节双扰动时, 非末边有固定正余量, 末边由 $8\sin(2\delta) > 1$ ($3 \leqslant a \leqslant 6$) 给出 $(8\sin(2\delta) - 1)\eta - O(\theta^2) \geqslant c_*\eta$, 确保中点目标角晚于入端至少 $c_*\eta$ 且择优后 $|B_R| \geqslant c_*\eta$.

在同一光滑圆模型分支上 $|t'_e| \leqslant C\eta^{-1}$, $|t''_e| \leqslant C\eta^{-3}$ (外框边 $t''_e = -Z_0 / (\rho^2 Y) - Z_0 / Y^3$), 切换为多边形量距与微调外框后同一量距值处的实际主角偏差仅为 $O(\theta^2 / \eta)$, 实际圆半径与量距仅差 $O(\theta^2)$. 圆整 $j$ 后, 宽度 $\asymp \eta^{10}$ 的整段上到达时刻的实际主角变化为 $O(\eta^9 + \theta)$, 故 $B_Q$ 在粗段内的波动仅为 $O(\eta^9 + \theta) = o(\eta^2)$, 对比中点下界 $|B_Q| \geqslant c_*\eta^2$ 知 $B_Q$ 在每个粗段内严格保号而不发生变号. 同时当 $h_* < 0$ 时中点目标角位于固定过渡闭内窗内, $j \geqslant c_* / \theta \gg m|h_*|$, 故对一切 $0 \leqslant i < m - 1$ 与 $0 \leqslant k < m$, 实际操作步数时刻 $j + i + k h_*$ 恒严格为正且早于普通窗, 亦不会在入端处变号越界. 切变项 $A_Q - t'_e B_Q$ 在整段内的波动为 $O(\eta^7 + \theta / \eta) = o(\eta)$, 使 2.1 节入口不等式在全粗段一致保持.

取粗段中点速率 $v := |B_Q| \geqslant c_*\eta^2$, 以最接近 $d_e / (v\theta)$ 的 $m$ 倍数将粗段按主量距等分为细格, 依 $B_Q$ 的恒定符号定向编号, 每连续 $m$ 格为一个径向块. 以本侧真实首带 (点在 $F$ 本侧半段内而 $\tau^{-1}$ 原像不在其内, 仅由实际边判定) 中的真实首点为入口代表, 对 $0 \leqslant i < m - 1$ 与 $0 \leqslant k < m$ 定义

$$
F_{i, k} := \tau^{-j - i - k h_*} H_Q^k \tau^{j + i}, \qquad B_k := F_{0, k} = \tau^{-j - k h_*} H_Q^k \tau^j.
$$

展开仿射旋转得 $F_{i, k} x = 1 + D^{k(1 - \epsilon h_*)}(x - 1) + D^{-\epsilon(j + i + k h_*)}(1 - D^k)(Q - 1)$, 线性旋转系数与 $i$ 无关, 故 $B_k^{-1} F_{i, k} x = x + \Delta_{i, k}$ 确为纯平移, 其中

$$
\Delta_{i, k} := D^{-k - \epsilon j}\big(D^{-\epsilon i} - 1\big)(1 - D^k)(Q - 1), \qquad \Delta_{i, 0} = 0, \qquad |\Delta_{i, k}| \leqslant 2ik\theta^2.
$$

记当前径向块第 $l$ 细格 ($0 \leqslant l < m$) 与本侧真实首带的交集为 $I_l$, 并记 2.5 节全部特殊支撑 ($U_R$ 及两类时的 $U_W$) 中落在本侧的特殊半行在本侧真实首带上的真实首点并集为 $Z_{\mathrm{sp}}$ (特殊成员所在主轨道于截线对侧的无特殊点半行仍属普通半行, 不列入 $Z_{\mathrm{sp}}$). 该径向块的角色 $0$ 有效首域精确定义为逐角色首带的等距交集并仅剔除整组中任一角色碰及本侧特殊半行的候选, 即

$$
U_{\mathrm{blk}} := \left(\bigcap_{l=0}^{m-1} B_l^{-1}(I_l)\right) \setminus \bigcup_{l=0}^{m-1} B_l^{-1}(Z_{\mathrm{sp}}).
$$

对本侧本类一切分支, 粗段, 径向块及角色 $0 \leqslant k < m$ 取不交并 $\bigsqcup B_k U_{\mathrm{blk}}$. 对紧贴截线 $t_c$ 本侧一步带 ($t \in (t_c - \theta, t_c)$ 或 $(t_c, t_c + \theta)$) 中的名义末点代表 $y$, 记从本侧真实首点沿 $\tau$ 走至名义点 $y$ (含真实首点与名义点 $y$ 本身) 的轨道总点数为 $L_y$, 则本支基本域边界与截线均先验固定, $L_y$ 是完全确定性的分片整数函数, 且真实首点恰为 $z = \tau^{-(L_y - 1)} y$. 定义一步带名义代表集上的入口有效集 $V_e$ 为全体使真实首点 $\tau^{-(L_y - 1)} y \in \bigsqcup B_k U_{\mathrm{blk}}$ 的名义代表 $y$ 组成的确定性多边形域.

将同一侧, 同一类, 同一分支与同一粗段下各块的 $U_{\mathrm{blk}}$ 按角色 $0$ 所在的 $h\theta$ 网格切分并赋予键 (同粗段不同块落入同一 $h\theta$ 网格者可共用一键), 每键独立抽取 $\{0, \ldots, m - 1\}$ 上的均匀随机目标 $e^v$. 在每个键切出的子片 $U$ 上取 $b = e^v$ 执行前缀递归, 第 $i$ 步对 $x \in P_i$ 实际取走的 $m$ 个物理点为

$$
H_Q^k \tau^{j + i} x = \tau^{j + i + k h_*}(F_{i, k} x), \qquad 0 \leqslant k < m.
$$

它们既是同一开片 $\tau^{j + i} P_i$ 的连续 $H_Q^k$ 旋转组, 又在角色 $k$ 代表 $z = F_{i, k} x$ 所在的半段上依次删去真实入口编号为 $j + i + k h_* \equiv i \pmod m$ ($0 \leqslant i < e$) 的严格递增点列. 拉回名义代表 $y$ 后, 在 $V_e$ 外置 $e^v(y) := 0$ 且实际删除数 $e(y) = 0$. 在 $V_e$ 内 $e^v(y)$ 均匀分布, $e(y) \in \{0, \ldots, e^v(y)\}$ 为实际完成前缀长, 向后续阶段交付的本半段入口余数定义为 $[L_y - e(y)]_m := (L_y - e(y)) \bmod m \in \{0, \ldots, m - 1\}$.

### 3.2 入口缺损带与共键读数接口

下面给出 $V_e$ 的缺损覆盖, 递归窄带线数及入口共键读数映射, 逐项对接 [全部行的同时选取](matching.md).

首先厘清 $V_e$ 边界的包含方向与宽带线性化依据. 从块内第 $k$ 细格真实首点 $z \in I_k$ 出发施 $B_l B_k^{-1}$ ($0 \leqslant l < m$), 以细格宽 $v\theta(1 + O(\theta\eta^{-10}))$ 为单位的格坐标增量为 $l - k + O(\eta)$, 以 $\theta$ 为单位的真实入端相位增量为 $(l - k)(\epsilon(A_Q - t'_e B_Q) - h_*) + O(\eta^7 + \theta\eta^{-3}) = O(\eta)$. 因此, $z$ 在第 $k$ 细格内的归一化坐标离 $\{0, 1\}$ 大于 $C\eta$, 入端相位小数部分离 $\{0, 1\}$ 大于 $C\eta$ 且 $z \notin \bigcup_{l=0}^{m-1} B_k B_l^{-1}(Z_{\mathrm{sp}})$, 是 $z \in B_k U_{\mathrm{blk}}$ (即 $y \in V_e$) 的充分条件而非定义本身. 取其逆否包含关系可知, 在一步带内除去临界折线与粗段分界点外, $V_e$ 的补集包含于宽几何边界带与特殊半行反查域的并集之中. 对宽几何边界带, 在物理直径 $O_m(\theta)$ 的任意局部圆盘内仅遇常数个入口分支与粗段. 在每个固定的光滑圆模型分支上 (取模 $1$ 小数部分之前先在实轴上计算), 用点折回前的真实主角 $t$ 减去同一光滑分支在圆半径 $\rho$ 处的圆模型首角并乘以 $\epsilon / \theta$ 作为连续抬起函数. 该光滑抬起函数在圆盘中心作一阶线性化后, 以 $\theta$ 为长度单位的梯度模长 $D_e$ 因主角沿切向导数有正下界而满足 $D_e \geqslant c_* > 0$, 同时由 $|t'_e| \leqslant C\eta^{-1}$ 满足 $D_e \leqslant C\eta^{-1}$, 圆盘上的二阶余项除以 $\theta$ 后为 $O(\theta\eta^{-3}) = o(\eta)$, 再叠加上 2.4 节折线端角支与多边形量距替换误差 $O(\theta\eta^{-1}) = o(\eta)$, 全部误差在取小数部分之前均远小于 $\eta$. 故相位离整数 $O(\eta)$ 的原像被 $O(D_e)$ 条以 $\theta$ 为单位宽 $O(\eta / D_e)$ 的平行直带覆盖, 同法线总投影宽为 $O(\eta)$. 径向细格坐标完全同理, 用光滑圆半径 $\rho / (v\theta)$ 在取单格小数部分之前线性化, 量距替换误差与二阶曲率误差均为 $O(\theta / v) = O(\theta\eta^{-2}) = o(\eta)$, 给出 $O(1 / v)$ 条以 $\theta$ 为单位宽 $O(v\eta)$ 的平行直带, 同法线总投影宽亦为 $O(\eta)$, 两族带区间总数不超过 $O(\eta^{-2})$. 对特殊半行反查域 $\tau^{L_y - 1} B_k B_l^{-1}(Z_{\mathrm{sp}})$, 虽然二维开方片 $U_R, U_W$ 穿过无穷多条连续参数半行, 但在入口块, 网格与折回分界线确定后, 已先用这些有限分界线连同各角色对 $(k, l)$ 反查折回途中所遇边界将特殊支撑共同切分, 并在所得固定分界线排列图的一个非空小室内选定直径不超过 $\theta^2$ 的小开方片 (若压在公共边上则按有限相邻分支一并计入, 全部在抽样前定完), 故仅涉有界个固定地址与固定有限种反查映射, 在一步带内只形成有界常数个物理直径 $O(\theta^2)$ 的确定性小多边形反查域.

其次控制 $V_e$ 内部发生 $e(y) \neq e^v(y)$ 的窄例外带线数 ($m = 2$ 时该集为空). 在直径 $O_m(\theta)$ 的局部内, 因各分支 $|t'_e| \leqslant C\eta^{-1}$, 确定性折回步数 $L_y - 1$ 仅有 $O(\eta^{-1})$ 种取值. 每种固定折回步数仅碰常数个多边形量距扇面与边界折线段, 局部内涉 $O(\eta^{-2})$ 个径向块与 $O_m(h^{-2})$ 条角色 $0$ 的 $h\theta$ 网格线. 由于 3.1 节的前缀递归在固定入口地址内至多反查 $m - 1$ 层固定小平移而不重选折回步数或跳入新粗段, 每个局部键在一切目标值下的失败域均落在 $\partial U$ 的固定常数个平移原像的 $4m^3\theta^2$ 邻带内, 这里 $\partial U$ 由局部真实细格边, 多边形边界, 角色 $0$ 网格线以及 $Z_{\mathrm{sp}}$ 在 $B_l^{-1}$ 下的有限条反像边界线段共同组成. 仅保留穿过该局部的真实分界线段所在直线, 对 $O(\eta^{-1})$ 种折回取并后, 局部内覆盖全部 $\{y \in V_e \text{ 且 } e(y) \neq e^v(y)\}$ 连同前述有界个直径 $O(\theta^2)$ 特殊反查域的先验确定性直线总数不超过 $C_m\eta^{-3}h^{-2}$ 条, 每条邻带物理宽度不超过 $C_m\theta^2$. 注意 [预留路径与逐点补齐](paths.md) 中的预装虚实位移差及实装微接线可能依赖预装阶段的随机选格而未必先验确定, 故绝不将其归入此处的先验确定性例外集.

最后给出入口随机键的共键读数式. 对任意名义代表 $y \in V_e$, 设其真实首点 $\tau^{-(L_y - 1)} y$ 落在第 $k$ 角色域 ($0 \leqslant k < m$), 则决定 $e^v(y)$ 的入口键由离散地址标签 (侧 $\epsilon$, 半径类, 入口分支, 入口粗段) 与角色 $0$ 平面上的 $h\theta$ 网格单元格心共同组成, 从名义代表 $y$ 到该角色 $0$ 网格读数点的精确保向等距映射为

$$
y \longmapsto B_k^{-1} \tau^{-(L_y - 1)} y.
$$

在该复合式中, $\tau^{-(L_y - 1)}$ 及 $B_k^{-1} = \tau^{-j} H_Q^{-k} \tau^{j + k h_*}$ 两端的主旋转幂均固定主转心 $1$ 不动, 唯独中间因子 $H_Q^{-k}$ 将主转心 $1$ 移动距离 $|(1 - D^{-k})(Q - 1)| \leqslant 2m\theta = O_m(\theta)$. 在物理直径 $O_m(\theta)$ 的任意局部观察域内, 由常数个分支粗段, $O(\eta^{-1})$ 种折回步数 $L_y - 1$ 与 $m$ 种角色下标 $k$ 组合而成的入口读数等距公式总数至多为 $O_m(\eta^{-1})$ 种. 在此几何与读数边界之上, 结合截线保护转心 $P = R^{-1}$ 满足的 $B_{R^{-1}}(t) \neq 0$ 与 $B'_{R^{-1}}(t) \neq 0$, 后续多角色几位共读筛除, 相位传播, 与预装随机源的联合事件及整表同时选取均交由 [全部行的同时选取](matching.md) 完成.

