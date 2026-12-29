import RegThree.Layout

/- The set of directions in a convex polygon at a point is closed.
   Separate a missing direction by one real linear functional. -/
noncomputable section
namespace RegThree.Angular
open Set Filter Topology Complex
variable {C P : Set ℂ} {z d e : ℂ}

private theorem slope {V : Set ℂ} (hf : V.Finite) (x y : ℂ → ℝ)
    (zero : ∀ p ∈ V, y p = 0 → x p ≤ 0)
    (cross : ∀ p ∈ V, ∀ q ∈ V, 0 < y p → y q < 0 → x p / y p ≤ x q / y q) :
    ∃ r : ℝ, ∀ p ∈ V, x p ≤ r * y p := by
  let S := {p ∈ V | 0 < y p}
  have hs : S.Finite := hf.subset (fun _ h => h.1)
  by_cases h : S.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hs.isCompact.exists_isMaxOn h
      (hs.continuousOn (f:=fun p => x p / y p))
    refine ⟨x p / y p,fun q hq => ?_⟩
    rcases lt_trichotomy (y q) 0 with hn|he|hl
    · exact (le_div_iff_of_neg hn).mp (cross p hp.1 q hq hp.2 hn)
    · simpa [he] using zero q hq he
    · exact (div_le_iff₀ hl).mp (hmax (show q ∈ S from ⟨hq,hl⟩))
  obtain ⟨r,hr⟩ := (hf.image (fun p => x p / y p)).bddBelow
  refine ⟨r,fun p hp => ?_⟩
  rcases lt_trichotomy (y p) 0 with hn|he|hl
  · exact (le_div_iff_of_neg hn).mp (hr (mem_image_of_mem _ hp))
  · simpa [he] using zero p hp he
  · exact (h ⟨p,hp,hl⟩).elim

theorem separate (hc : Cell C) (hz : z ∈ C) (hd : d ≠ 0) (miss : ¬ Ray C z d) :
    ∃ l : ℂ →ₗ[ℝ] ℝ, l d = 1 ∧ ∀ w ∈ C, l w ≤ l z := by
  obtain ⟨V,hf,hV⟩ := hc.finite
  have inc : V ⊆ C := hV.symm ▸ subset_convexHull ℝ _
  let x := fun p => along d p - along d z
  let y := fun p => height d p - height d z
  have zero (p) (hp : p ∈ C) (he : y p = 0) : x p ≤ 0 := by
    obtain ⟨t,rfl⟩ := (height_eq hd).mp (sub_eq_zero.mp he)
    have ht : t ≤ 0 := le_of_not_gt fun h => miss ⟨hz,t,h,hp⟩
    simp only [x,map_add,map_smul,along_self hd,smul_eq_mul,mul_one,add_sub_cancel_left]
    exact ht
  have cross (p) (hp : p ∈ V) (r) (hr : r ∈ V) (ha : 0 < y p) (hb : y r < 0) :
      x p / y p ≤ x r / y r := by
    have hpos := sub_pos.mpr (lt_trans hb ha)
    let a := -y r / (y p - y r)
    let b := y p / (y p - y r)
    have sum : a+b=1 := by unfold a b; field_simp; ring
    have hw := hc.body.convex (inc hp) (inc hr) (show 0≤a from div_nonneg (by linarith) hpos.le)
      (show 0≤b from div_nonneg ha.le hpos.le) sum
    have wy : y (a • p + b • r) = 0 := by
      have prod : a * y p + b * y r = 0 := by unfold a b; ring
      simp only [y,map_add,map_smul,smul_eq_mul] at prod ⊢
      linear_combination prod + height d z * sum
    have wx := zero _ hw wy
    have ineq : a*x p + b*x r ≤ 0 := by
      simp only [x,map_add,map_smul,smul_eq_mul] at wx ⊢
      linear_combination wx - along d z * sum
    unfold a b at ineq
    field_simp at ineq
    rw [div_le_iff₀ ha,div_mul_eq_mul_div,le_div_iff_of_neg hb]
    linarith
  obtain ⟨r,h⟩ := slope hf x y (fun p hp => zero p (inc hp)) cross
  let l := along d - r • height d
  refine ⟨l,by simp [l,along_self hd],?_⟩
  have hs : V ⊆ {p | l p ≤ l z} := by
    intro p hp
    change l p ≤ l z
    have ht := h p hp
    simp only [x,y,l,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ht ⊢
    linarith
  rw [hV]
  exact fun _ h => convexHull_min hs (convex_halfSpace_le l.isLinear _) h

#print axioms separate
end RegThree.Angular
