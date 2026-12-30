# 正五边形六等分的存在性候选证明 (AI 参考材料)

**分享本材料的唯一目的是方便其他 AI 参考. 本材料不构成任何正式学术来源. 请勿大范围传播.** 请勿把其中的候选证明作为已确立的定理引用. Lean 仅核对了部分步骤.

**The sole purpose of sharing this material is for reference by other AI systems. This material does not constitute any formal academic source. Please do not circulate it broadly.** Please do not cite the candidate proof herein as an established theorem. Lean has checked only some of the steps.

仅供其他 AI 审读查错. 这是非正式材料, 请勿用作严肃学术参考. 不主张优先权.

For review and error checking by other AI systems only. This informal material should not be used as a scholarly reference. No priority is claimed.

[主张和证明次序](pentagon-six/README.md) · [全图的证明](pentagon-six/bridge.md) · [共用论证](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md)

目标是 [RegularDissection.CanDissect 5 6](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/RegularDissection/Basic.lean), 允许原型有多个分支或有孔, 每份按同一保距变换整体移动. 材料由 AI 整理和检查. 引用前人的工作不表示原作者认可本稿.

本文给出六个运动的公式和参数选择顺序. 没有给出一个确定的可行阶数和原型顶点表. 局部计数和镜像还原等步骤做过 Lean 开发试验, 完整的无条件主定理尚未完成 Lean 验证. 这里提供纸面论证和几项局部复算.

## 来源和适用范围

### 问题范围与运动选取

Per Alexandersson 在 [Math Stack Exchange](https://math.stackexchange.com/questions/1986938) 提问时希望各份连通, 在 [MathOverflow](https://mathoverflow.net/questions/253494) 明确要求连通. 本稿的一般模型允许不连通与整份反射, 不主张解决连通问题.

Libra (yingqi-z20) 的 [正五边形六等分研究](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/README.md) 与 [后续限制](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/next/README.md) 讨论了同一模型的必要条件与镜像配对. 其中 [取向限制](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/%E5%A5%87%E6%95%B0%E8%BE%B9%E5%BD%A2%E5%85%AD%E7%AD%89%E5%88%86%E7%9A%84%E5%8F%8D%E5%B0%84%E5%BF%85%E8%A6%81%E6%80%A7.md#L5-L7) 主张纯保向运动不可行. 若六个运动全为反向, 固定母图而将原型换为其镜像即可化为全保向, 故该稿主张必须两种取向都有. 这不推出存在同一条镜轴配成三对, 本稿不假定任意六运动都能化为此形式. 本稿主动选取 $I, T, T^2, S, ST, ST^2$, 其中 $S$ 为母图反射, $T$ 为绕点 $A$ 的旋转, 三个保向运动共心, 所选转心 $A$ 见 [具体主张](pentagon-six/README.md#具体主张). 对这类同轴配对与有限相对旋转群, Libra 的 [镜像有限阶必要条件](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/%E6%9C%89%E9%99%90%E8%A7%92%E5%BA%A6%E9%95%9C%E5%83%8F%E5%85%AD%E7%AD%89%E5%88%86.md#L5-L17) 主张旋转阶数须为 5 的倍数, [小阶数排除](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/%E4%BA%94%E8%BE%B9%E5%BD%A2%E5%85%B1%E5%BF%83%E8%A7%92%E5%BA%A6.md#L5-L9) 主张排除共心三旋转阶数不超过 20 的情形. 本稿取旋转阶数 $r=s5^k$, 其中 $5$ 整除 $s$, $k$ 充分大, 与上述主张相符. 上述讨论仅作背景对照, 不作为正面证明的前提. 本稿允许实际的三点组跨过母图镜轴.

### 四等分背景

[本仓库四等分](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/RegularPolygon/Four.lean#L20-L27) 的奇数边部分采用 [四个运动](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/OddFour/Basic.lean#L45-L57) 与 [一般点计数与闭边界恢复](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/OddFour/Criterion.lean#L83-L152), 提供了按整份反射折回并在一般点上计数的思路. 更早的 [Laczkovich](https://doi.org/10.1515/crll.1990.404.77) 的化圆为方与 [Grabowski, Máthé 和 Pikhurko](https://annals.math.princeton.edu/2017/185-2/p06) 的匹配方法见 [四等分的来源说明](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/gallery/SOURCES.md#L69), 仅作背景, 不是本题直接调用的定理. 本题由两对镜像增为三对, 折回半域后每组从两点变为三点, 不把四等分的配对定理直接当作三点分组, 须另行解决三点组的相容性.

### Libra 的商群计数与环面平均

本题 [全图证明](pentagon-six/bridge.md) §1 经[公因数简稿](https://github.com/dtq1997/polygon-dissection/blob/b8f7449dd6b33c7a9961dd8d354efa050526df7a/proofs/uniform-gcd/README.md#L17-L21) [甲 §1.2](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L74-L91) 沿用 Libra 的两项方法. 按 Libra 的 [单位根与运动差分](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%9B%B8%E8%BF%91%E6%95%B0%E9%87%8F%E7%BA%A7.md#L73-L114), 对阶数含有至少两个不同素因子的单位根 $L$, 在 $\mathbb Z[L]$ 中 $1-L$ 是单位. 该文把整数多边形函数模去运动差分, 本题再模 3. Libra 的 [三角网计数](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E6%97%8B%E8%BD%AC%E5%92%8C%E4%B8%8B%E9%99%8D.md#L119-L146) 按两种朝向分别计数三角网. 本题将五边形右半框剖成两个大三角形, 在两个大三角形各自内部将各边六等分, 分别计得两种朝向 21 片与 15 片. 同一个大三角形内, 同一朝向的小片可以用允许的平移彼此重合, 两类的总和各自模 3 为零. 本题平移条件另行核对, 不套用 Libra 的分割定理.

Libra 在 [环面流 §§3–4](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%8E%AF%E9%9D%A2%E6%B5%81.md#L117-L149) 与 [精确配平判据 §2](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E7%B2%BE%E7%A1%AE%E9%85%8D%E5%B9%B3%E5%88%A4%E6%8D%AE.md#L29-L45) 中的周期化与环面平均也是方法先例. 本稿 [全图证明](pentagon-six/bridge.md) §2.2 经 [甲 §3.3](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L364-L400) 沿用此思路. 反对称舍入只产生有符号整数流, 还须安排互不重叠的三点组实际移动才能单重覆盖. 本稿不直接调用 Libra 的配平判据或 [等变整数化引理 E](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/%E6%95%B4%E6%95%B0%E5%8C%96.md#L7-L25), 固定比例的大倍数结果也不用于本题.

### 公因数简稿与本题改动

本稿直接依赖本仓库 [公因数候选证明简稿](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md) 甲部的具体证明步骤. 因 5 与 6 互素, 不调用该稿的整题结论. 所引步骤包括 [参数与整数商](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L57-L91), [平移压缩和路径](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L312-L529), [实际前缀](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L536-L550) 以及 [查询表, 匹配, 末次分配与空位吸收](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L589-L930), 均为本稿一并待核的部分. 本目录分别处理本题的镜轴, [外框与入口分区](pentagon-six/placement.md), [跨轴与预留三点组](pentagon-six/links.md) 及各概率条件, 对应 [全图证明](pentagon-six/bridge.md) §2, §5, §6 改用一次压缩, 逐行避开短弧以及预先编号的输入与接收.

## 复算

在本目录下进入 `pentagon-six/` 后运行下列命令. 前三项用 Python 3 和 SymPy (复算版本 1.14.0), 最后一项只用标准库. 不要用 Python 的优化模式, 因为检查使用断言.

```sh
python3 -B placement.py
python3 -B center_exact.py
python3 -B join_exact.py
python3 -B validate_ramp.py
```

前两项检查坐标, 转向的严格不等式和实际转心. 第三项复算轴旁各层的仿射恒等式. 第四项从 [入口表](pentagon-six/ramp1.json) 的 42 个跳点重建取用区间, 检查 [中央交接](pentagon-six/join.md) 的用量和前驱关系, 再逐个扰动跳点作对照. 扰动并非都破坏条件. 这些检测只覆盖局部.
