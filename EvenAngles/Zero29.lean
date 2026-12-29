import EvenAngles.Sweep29
import EvenAngles.Profile29

/- For a fixed endpoint the signed angular jumps sum to zero.
   Sum over endpoints afterwards. No simple-boundary hypothesis is used. -/
noncomputable section
namespace RegThree.Boundary
open Function Complex
open scoped ComplexConjugate
variable {n : ℕ} {Q : Set ℂ}

theorem pull_value (hp : Region Q) {d : ℂ} (hd : d ≠ 0) (y : Circle) :
    (y:ℂ)⁻¹ * M 1 (tips (turn y Q) d) =
    ∑ᶠ z, (tip Q z (d/y) : ℂ) * z := by
  change (y:ℂ)⁻¹ * (∑ᶠ z, ((tips (turn y Q) d).coeff z : ℂ) * z ^ 1) = _
  rw [← finsum_comp_equiv (rotation y).toEquiv,mul_finsum]
  apply finsum_congr
  intro z
  change (y:ℂ)⁻¹ * (((tips (turn y Q) d).coeff ((y:ℂ)*z) : ℂ) * ((y:ℂ)*z)^1) = _
  rw [(hp.turned y).coeff hd,tip_turn,mul_div_cancel_left₀ _ (Circle.coe_ne_zero y),pow_one]
  have hy := Circle.coe_ne_zero y
  field_simp

theorem all_zero (hp : Region Q) {d : ℂ} (hd : d ≠ 0) :
    (∑ᶠ y : Circle, (y:ℂ)⁻¹ * M 1 (tips (turn y Q) d)) = 0 := by
  classical
  have hf := hp.finite_angles hd
  let S := hf.toFinset
  have off (y : Circle) (hy : y ∉ S) : tips (turn y Q) d = 0 := by
    by_contra h
    exact hy (hf.mem_toFinset.mpr h)
  have hs (z : ℂ) (y : Circle) (hy : y ∉ S) : tip Q z (d/y) = 0 := by
    have h := (hp.turned y).coeff hd ((y:ℂ)*z)
    rw [tip_turn,mul_div_cancel_left₀ _ (Circle.coe_ne_zero y),off y hy] at h
    simpa using h.symm
  have hz (y : Circle) : HasFiniteSupport (fun z => (tip Q z (d/y):ℂ)*z) :=
    ((hp.finite_tip (div_ne_zero hd (Circle.coe_ne_zero y))).comp
      (g:=fun a : ℤ => (a:ℂ)) (by simp)).fun_mul_left _
  rw [finsum_eq_sum_of_support_subset _ (s:=S) (by
    intro y h
    by_contra hy
    exact h (by simp [off y hy]))]
  simp_rw [pull_value hp hd]
  rw [← finsum_sum_comm _ _ (fun y _ => hz y)]
  have h (z : ℂ) : ∑ y ∈ S, (tip Q z (d/y):ℂ)*z = 0 := by
    rw [← Finset.sum_mul,← Int.cast_sum,Angular.sweep hp hd z S (hs z)]
    simp
  simp [h]

theorem total_W (hp : Region Q) (hn : 5≤n) (j : ℕ) (c : Bool) :
    (∑ᶠ y, W n j Q c y) = 0 := by
  have hq : Region (reflect c Q) := by cases c; exact hp; exact hp.flipped
  have eq (y : Circle) : conj (W n j Q c y) =
      ((y:ℂ)⁻¹ * M 1 (tips (turn y (reflect c Q)) (rayDir n j))) * (rayDir n j)⁻¹ := by
    rw [W,map_mul,value_real hp hn,← inv_eq_conj (Circle.norm_coe _),div_eq_mul_inv,← mul_assoc]
    rfl
  apply (starRingEnd ℂ).injective
  rw [map_zero,map_finsum _ (finite_W hp hn j c)]
  simp_rw [eq]
  rw [← finsum_mul,all_zero hq (rayDir_ne hn j),zero_mul]

#print axioms total_W
end RegThree.Boundary
