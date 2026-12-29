import EvenAngles.Cone29

/- One-sided angular limits. Inside a cell, a transverse probe also
   detects every ray at sufficiently small positive angle, and conversely. -/
noncomputable section
namespace RegThree.Angular
open Set Filter Topology Complex
variable {C P : Set ℂ} {z d e : ℂ}

variable {α : Type*} {F : Filter α} {x y : α → ℝ}

theorem near_ray (hc : Cell C) (hd : d ≠ 0) (he : (e/d).im ≠ 0)
    (hx : Tendsto x F (𝓝 1)) (hy : Tendsto y F (𝓝[>] 0)) :
    ∀ᶠ t in F, Ray C z (x t • d + y t • e) ↔ Touch C z d e := by
  have xp := hx.eventually_const_lt (show (0:ℝ)<1 from zero_lt_one)
  have yp : ∀ᶠ t in F, 0 < y t := hy.eventually eventually_mem_nhdsWithin
  have y0 := hy.mono_right nhdsWithin_le_nhds
  by_cases h : Touch C z d e
  · have hr := h.ray hc.body.closed
    have u := eventually_bind.mp (sector_inside hc.body hr (h.side he))
    obtain ⟨a,ha,hu⟩ := (eventually_mem_nhdsWithin.and u).exists
    change 0 < a at ha
    have ht : Tendsto (fun t => a / x t * y t) F (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,(xp.and yp).mono fun t hh => mul_pos (div_pos ha hh.1) hh.2⟩
      simpa only [Pi.div_apply,div_one,mul_zero] using
        ((tendsto_const_nhds (x:=a)).div hx one_ne_zero).mul y0
    filter_upwards [xp,ht.eventually (eventually_map.mp hu)] with t hxt ht'
    refine iff_of_true ⟨hr.1,a / x t,div_pos ha hxt,?_⟩ h
    rw [smul_add,smul_smul,div_mul_cancel₀ _ hxt.ne',smul_smul,← add_assoc]
    exact interior_subset ht'
  by_cases hr : Ray C z d
  · filter_upwards [yp] with t ht
    refine iff_of_false (fun ⟨_,a,ha,hw⟩ => h ((touch_iff hc.body he).mpr ⟨hr,_,hw,?_⟩)) h
    rw [add_sub_cancel_left]
    change 0 < height d _ * height d e
    rw [map_smul,map_add,map_smul,map_smul,height_self,smul_zero,zero_add,
      smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc]
    exact mul_pos ha (mul_pos ht (mul_self_pos.mpr he))
  by_cases hz : z ∈ C
  · obtain ⟨l,hl,lo⟩ := separate hc hz hd hr
    have ht : Tendsto (fun t => x t + y t * l e) F (𝓝 1) := by
      simpa only [zero_mul,add_zero] using hx.add (y0.mul_const (l e))
    filter_upwards [ht.eventually_const_lt zero_lt_one] with t ht'
    refine iff_of_false (fun ⟨_,a,ha,hw⟩ => ?_) h
    have b := lo _ hw
    rw [map_add,map_smul,map_add,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,mul_one] at b
    exact (not_lt.mpr b) (lt_add_of_pos_right _ (mul_pos ha ht'))
  exact Eventually.of_forall fun _ => iff_of_false (fun r => hz r.1) h

def reaches (K : Set (Set ℂ)) (z v : ℂ) : Prop := ∃ C ∈ K, Ray C z v

theorem near_all {K : Set (Set ℂ)} (hf : K.Finite) (hk : ∀ C ∈ K, Cell C)
    (hd : d ≠ 0) (he : (e/d).im ≠ 0)
    (hx : Tendsto x F (𝓝 1)) (hy : Tendsto y F (𝓝[>] 0)) :
    ∀ᶠ t in F, reaches K z (x t • d + y t • e) ↔ Touch (⋃₀ K) z d e := by
  have u : ∀ᶠ t in F, ∀ C ∈ K, Ray C z (x t • d + y t • e) ↔ Touch C z d e :=
    (eventually_all_finite hf).mpr fun C h => near_ray (hk C h) hd he hx hy
  filter_upwards [u] with t ht
  rw [touch_sUnion hf,reaches]
  exact exists_congr fun C => and_congr_right (ht C)

#print axioms near_all
end RegThree.Angular
