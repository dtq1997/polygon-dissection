import EvenAngles.Owners

/- Adapted from the verified RegThree files of the regular triangle-division project.
   Only the layout-dependent declarations are generalized to any number of copies. -/
noncomputable section
variable {copies : ℕ}
namespace RegThree
open Complex Set Filter
open scoped ComplexConjugate
variable {n : ℕ} {L : Many n copies} {i : Fin (copies + 2)} {p d z : ℂ} {P : Set ℂ}
namespace Many

theorem cancel (hd : d ≠ 0) (hi : tip (L.part i) z d ≠ 0) (ht : tip (frame n 1) z d = 0) :
    ∃ j, j ≠ i ∧ tip (L.part j) z d ≠ 0 := by
  by_contra! no
  have he := sum_tip L.region L.cover L.apart z hd
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => no j hj),ht] at he
  exact hi he


theorem Contact.tip (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hd : d ≠ 0) :
    RegThree.tip L.P p d = RegThree.tip (frame n (L.base i)) (L.radius i p) d := by
  have h0 (m) (hm : m ≠ i) : RegThree.tip ((L.f i).symm '' L.part m) p d = 0 := by
    by_contra ht
    obtain ⟨w,hw,he⟩ := tip_mem ((L.region m).image (L.f i).symm).closed ht
    have hw' : L.f i p ∈ L.part m := by rw [← he,IsometryEquiv.apply_symm_apply]; exact hw
    exact hm (owner hn hs hc.corner hw' ⟨_,hc.mem,rfl⟩)
  have he : (L.f i).symm '' L.part i = L.P := by simp [part,image_image]
  have hsum := sum_tip_image L.region L.cover L.apart (L.f i).symm p hd
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => h0 j hj),
    he,L.back_frame,tip_shift] at hsum
  exact hsum

theorem pull_touch (L : Many n copies) (i) (z d e : ℂ) :
    Touch (L.part i) z d e ↔ Touch L.P ((L.f i).symm z) (L.pullDir i d) (L.pullDir i e) := by
  have h (x) : x ∈ L.part i ↔ (L.f i).symm x ∈ L.P := by
    constructor
    · rintro ⟨w,hw,rfl⟩; rwa [IsometryEquiv.symm_apply_apply]
    · exact fun hw => ⟨_,hw,IsometryEquiv.apply_symm_apply ..⟩
  simp only [Touch,probe,frequently_bind,frequently_map,h,L.pull_add]

theorem pull_tip (L : Many n copies) (i) (z d : ℂ) : tip (L.part i) z d ≠ 0 ↔
    tip L.P ((L.f i).symm z) (L.pullDir i d) ≠ 0 := by
  rw [tip,tip,jump,jump,jump,jump]
  simp only [L.pull_touch,pullDir]
  cases (L.stance i).rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,map_mul,
    conj_I,mul_neg,neg_mul,neg_neg,mul_assoc]
  omega

end Many
end RegThree
#print axioms RegThree.Many.Contact.tip
