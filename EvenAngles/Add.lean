import RegThree.Intercept

/- The transverse probes of RegThree.Jump are additive over any
   finite partition. No third tile or connectedness is needed. -/
noncomputable section
namespace RegThree
open Set Complex Filter
variable {ι : Type*} [Fintype ι] {P : ι → Set ℂ} {T : Set ℂ}

theorem sum_touch (reg : ∀ i, Region (P i)) (cov : (⋃ i, P i)=T)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (z : ℂ) {d e : ℂ} (hne : (e/d).im ≠ 0) :
    ∑ i, bit (Touch (P i) z d e) = bit (Touch T z d e) := by
  classical
  have he : Touch T z d e ↔ ∃ i, Touch (P i) z d e := by
    simp only [← cov,Touch,mem_iUnion,frequently_exists]
  by_cases ht : Touch T z d e
  · obtain ⟨i,hi⟩ := he.mp ht
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [bit_true hi,bit_true ht]
    intro j _ hj
    apply bit_false
    intro h
    obtain ⟨_,hx,hy⟩ := (((reg j).inside hne h).and ((reg i).inside hne hi)).exists
    exact disjoint_left.mp (dis hj) hx hy
  rw [bit_false ht]
  exact Finset.sum_eq_zero fun i _ => bit_false (fun h => ht (he.mpr ⟨i,h⟩))

theorem sum_tip (reg : ∀ i, Region (P i)) (cov : (⋃ i, P i)=T)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (z : ℂ) {d : ℂ} (hd : d≠0) :
    ∑ i, tip (P i) z d = tip T z d := by
  have h (v : ℂ) (hv : v≠0) : ∑ i, jump (P i) z v = jump T z v := by
    unfold jump
    rw [Finset.sum_sub_distrib,sum_touch reg cov dis z (left_ne hv),
      sum_touch reg cov dis z (right_ne hv)]
  unfold tip
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,h d hd,h (-d) (neg_ne_zero.mpr hd)]

theorem sum_tip_image (reg : ∀ i, Region (P i)) (cov : (⋃ i, P i)=T)
    (dis : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (g : Iso) (z : ℂ) {d : ℂ} (hd : d≠0) :
    ∑ i, tip (g '' P i) z d = tip (g '' T) z d := by
  apply sum_tip (fun i => (reg i).image g) (by rw [← cov,image_iUnion]) _ z hd
  intro i j hij
  rw [← iso_int,← iso_int,disjoint_image_iff g.injective]
  exact dis hij

end RegThree
#print axioms RegThree.sum_tip_image
