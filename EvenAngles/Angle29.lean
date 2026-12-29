import EvenAngles.Near29
import RegThree.Regular
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/- For increasing t the direction d / exp(t) turns clockwise.
   Its right-hand value uses the negative transverse direction. -/
noncomputable section
namespace RegThree.Angular
open Set Filter Topology Complex
variable {C P : Set ℂ} {z d e : ℂ}

theorem clockwise (s t : ℝ) (d : ℂ) :
    d / (Circle.exp s : ℂ) =
    Real.cos (t-s) • (d / (Circle.exp t : ℂ)) +
    Real.sin (t-s) • (d / (Circle.exp t : ℂ) * I) := by
  have h : cis (t-s) = Real.cos (t-s) + (Real.sin (t-s):ℂ)*I := by
    simpa only [cis,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im] using (re_add_im (cis (t-s))).symm
  have he : cis (t-s) * (d / (Circle.exp t:ℂ)) = d / (Circle.exp s:ℂ) := by
    rw [cis_sub]
    change ((Circle.exp t:ℂ) / (Circle.exp s:ℂ)) * (d / (Circle.exp t:ℂ)) = _
    have hs := Circle.coe_ne_zero (Circle.exp s)
    have ht := Circle.coe_ne_zero (Circle.exp t)
    field_simp
  rw [← he,h,real_smul,real_smul]
  ring

theorem trig {α : Type*} {F : Filter α} {u : α → ℝ} (h : Tendsto u F (𝓝[>] 0)) :
    Tendsto (fun t => Real.cos (u t)) F (𝓝 1) ∧
    Tendsto (fun t => Real.sin (u t)) F (𝓝[>] 0) := by
  have h0 := h.mono_right nhdsWithin_le_nhds
  refine ⟨by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp h0,tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp h0,?_⟩⟩
  filter_upwards [h.eventually eventually_mem_nhdsWithin,h0.eventually_lt_const Real.pi_pos]
    with t hp ht
  exact Real.sin_pos_of_pos_of_lt_pi hp ht

def arc (d : ℂ) (t : ℝ) : ℂ := d / (Circle.exp t:ℂ)

theorem arc_ne (hd : d ≠ 0) (t : ℝ) : arc d t ≠ 0 :=
  div_ne_zero hd (Circle.coe_ne_zero _)

variable {K : Set (Set ℂ)}

theorem before (hf : K.Finite) (hk : ∀ C ∈ K, Cell C) (hd : d ≠ 0) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, reaches K z (arc d s) ↔
      Touch (⋃₀ K) z (arc d t) (arc d t * I) := by
  have ht : Tendsto (fun s => t-s) (𝓝[<] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    case refine_2 =>
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hs))
    simpa [Pi.sub_apply] using (tendsto_const_nhds (x:=t)).sub
      (show Tendsto (fun s => s) (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds)
  obtain ⟨hx,hy⟩ := trig ht
  filter_upwards [near_all (z:=z) hf hk (arc_ne hd t) (left_ne (arc_ne hd t)) hx hy] with s hs
  rw [arc,clockwise s t]
  exact hs

theorem after (hf : K.Finite) (hk : ∀ C ∈ K, Cell C) (hd : d ≠ 0) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, reaches K z (arc d s) ↔
      Touch (⋃₀ K) z (arc d t) (-(arc d t * I)) := by
  have ht : Tendsto (fun s => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    case refine_2 =>
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hs))
    simpa [Pi.sub_apply] using (show Tendsto (fun s => s) (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x:=t))
  obtain ⟨hx,hy⟩ := trig ht
  filter_upwards [near_all (z:=z) hf hk (arc_ne hd t) (right_ne (arc_ne hd t)) hx hy] with s hs
  rw [arc,clockwise s t,← neg_sub s t,Real.cos_neg,Real.sin_neg,neg_smul,← smul_neg]
  exact hs

#print axioms after
end RegThree.Angular
