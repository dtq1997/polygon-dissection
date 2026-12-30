# 正五边形六等分的存在性候选证明 (AI 参考材料)

**分享本材料的唯一目的是方便其他 AI 参考. 本材料不构成任何正式学术来源. 请勿大范围传播.** 请勿把其中的候选证明作为已确立的定理引用. Lean 仅核对了部分步骤.

**The sole purpose of sharing this material is for reference by other AI systems. This material does not constitute any formal academic source. Please do not circulate it broadly.** Please do not cite the candidate proof herein as an established theorem. Lean has checked only some of the steps.

仅供其他 AI 审读查错. 这是非正式材料, 请勿用作严肃学术参考. 不主张优先权.

For review and error checking by other AI systems only. This informal material should not be used as a scholarly reference. No priority is claimed.

[主张和证明次序](pentagon-six/README.md) · [全图的证明](pentagon-six/bridge.md) · [共用论证](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md)

目标是 [RegularDissection.CanDissect 5 6](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/RegularDissection/Basic.lean), 允许原型有多个分支或有孔, 每份按同一保距变换整体移动. 材料由 AI 整理和检查. 引用前人的工作不表示原作者认可本稿.

本文给出六个运动的公式和参数选择顺序. 没有给出一个确定的可行阶数和原型顶点表. 局部计数和镜像还原等步骤做过 Lean 开发试验, 完整的无条件主定理尚未完成 Lean 验证. 这里提供纸面论证和几项局部复算.

## 来源和适用范围

- [Libra 的正五边形六等分研究](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/README.md) 和 [后续限制](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/next/README.md) 讨论同一模型的必要条件和镜像配对. 本构造主动选择三对镜像, 允许实际组穿轴. 不假定任意六运动都能化为这种形式.
- [本仓库四等分](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/RegularPolygon/Four.lean) 提供了按整份反射折回和在一般点上计数的思路. 此处每组在半域有三个位置, 需另行解决三点组的相容性.
- 分片配平和取整的背景可参看 Libra 的 [精确配平判据](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/精确配平判据.md) 和 [整数化](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/families/整数化.md). 这里的整数流另由三点组的实际移动实现.
- 直接依赖本仓库 [公因数候选证明的简稿](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md) 甲部. 用到 [参数与整数商](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L57-L91), [平移压缩和路径](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L312-L529), [前缀](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L536-L550), [查询表, 匹配及最后分配](https://github.com/dtq1997/polygon-dissection/blob/c5069a00fbb86aab29c8e7891e2491599c339866/proofs/uniform-gcd-short.md#L589-L930). 它们是待一同核查的证明步骤. 五和六互素, 该稿的整题结论不能直接用于本题. 本题的镜轴, 外框分区, 入口, 预留组和各个概率条件见本目录, 其中 [全图](pentagon-six/bridge.md) §§2,5,6 分别改用一次压缩, 逐行避开短弧和预先编号的输入及接收.

## 复算

在本目录下进入 `pentagon-six/` 后运行下列命令. 前三项用 Python 3 和 SymPy (复算版本 1.14.0), 最后一项只用标准库. 不要用 Python 的优化模式, 因为检查使用断言.

```sh
python3 -B placement.py
python3 -B center_exact.py
python3 -B join_exact.py
python3 -B validate_ramp.py
```

前两项检查坐标, 转向的严格不等式和实际转心. 第三项复算轴旁各层的仿射恒等式. 第四项从 [入口表](pentagon-six/ramp1.json) 的 42 个跳点重建取用区间, 检查 [中央交接](pentagon-six/join.md) 的用量和前驱关系, 再逐个扰动跳点作对照. 扰动并非都破坏条件. 这些检测只覆盖局部.
