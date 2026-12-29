import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/- The two equations of §5.2 after zᵢ = εᵢ t / wᵢ. The two leading
   linear forms are used as coordinates x,y. The correction need
   only be C¹ near zero, and any open nonvanishing tests can be kept. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Filter Set Topology
abbrev Params := ℂ × ℂ × ℂ

theorem small_solution {f g : Params → ℂ} {P : Params → Prop}
    (hf : ContDiffAt ℂ 1 f 0) (hg : ContDiffAt ℂ 1 g 0)
    (hp : ∀ᶠ p in 𝓝 0, P p) :
    ∃ p, P p ∧ p.1 ≠ 0 ∧ p.2.1 + p.1 * f p = 0 ∧ p.2.2 + p.1 * g p = 0 := by
  let D : Params → Params := fun p => (0, f p - f 0, g p - g 0)
  have hd : ContDiffAt ℂ 1 D 0 :=
    contDiffAt_const.prodMk ((hf.sub contDiffAt_const).prodMk (hg.sub contDiffAt_const))
  have h0 : D 0 = 0 := by simp [D]
  let F : Params → Params := fun p => p + p.1 • D p
  have ht : HasStrictFDerivAt (@Prod.fst ℂ (ℂ × ℂ)) (ContinuousLinearMap.fst ℂ _ _) (0 : Params) :=
    hasStrictFDerivAt_fst
  have hs : HasStrictFDerivAt F (ContinuousLinearMap.id ℂ Params) 0 := by
    have he := (hasStrictFDerivAt_id (𝕜:=ℂ) (0 : Params)).add
      (ht.smul (hd.hasStrictFDerivAt_fderiv one_ne_zero))
    simp only [h0, Prod.fst_zero, zero_smul, ContinuousLinearMap.smulRight_zero, add_zero] at he
    exact he
  have hi : F '' {p | P p} ∈ 𝓝 (0 : Params) := by
    have he : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℂ Params).toContinuousLinearMap 0 := hs
    have hm := he.map_nhds_eq_of_equiv
    rw [show F 0 = 0 by simp [F]] at hm
    rw [← hm]
    exact image_mem_map hp
  let v : ℂ → Params := fun t => (t, -(t * f 0), -(t * g 0))
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have hc : Continuous v := by unfold v; fun_prop
    have hv0 : v 0 = 0 := by simp [v]
    exact hv0 ▸ (show Tendsto v (𝓝 0) (𝓝 (v 0)) from hc.tendsto 0)
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), v t ∈ F '' {p | P p} :=
    (hv.eventually (eventually_mem_set.mpr hi)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht0, p, hP, heq⟩ := (eventually_mem_nhdsWithin.and he).exists
  have ht' : t ≠ 0 := ht0
  have ht1 : p.1 = t := by simpa [F,D,v] using congrArg Prod.fst heq
  refine ⟨p,hP,ht1.trans_ne ht',?_,?_⟩
  · have hu : p.2.1 + p.1 * (f p - f 0) = -(p.1 * f 0) := by
      simpa [F,D,v,← ht1] using congrArg (fun x => x.2.1) heq
    linear_combination hu
  · have hu : p.2.2 + p.1 * (g p - g 0) = -(p.1 * g 0) := by
      simpa [F,D,v,← ht1] using congrArg (fun x => x.2.2) heq
    linear_combination hu

#print axioms small_solution
end RegularDissection.EvenAngles
