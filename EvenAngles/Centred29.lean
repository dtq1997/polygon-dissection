import EvenAngles.Evaluated29

/- §5.1. Change signs on the reversed pairs and subtract the two
   equations at each point. This is the input to balance.constant. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}
variable {Q : Set ℂ} {a : ℂ}

theorem balance_of_model (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n) :
    balance q.a := by
  intro z hz
  let w := fun i => if i ∈ q.I then z i else -z i
  have hw (i) : w i ≠ 0 := by unfold w; split <;> simp [hz]
  let X := fun i => q.eval w (G n 0 Q (q.a i) false)
  let Y := fun i => q.eval w (G n 0 Q (q.a i) true)
  have h := q.coordinate L hn ho 0 hw false
  have g := q.coordinate L hn ho 0 hw true
  have d₁ : ∑ i ∈ q.I, w i * X i = ∑ i ∈ q.I, z i * X i :=
    sum_congr rfl fun i hi => by simp [w,hi]
  have d₂ : ∑ i ∈ q.Iᶜ, (w i)⁻¹ * Y i = -(∑ i ∈ q.Iᶜ, (z i)⁻¹ * Y i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [w,mem_compl.mp hi]
  have d₃ : ∑ i ∈ q.Iᶜ, w i * X i = -(∑ i ∈ q.Iᶜ, z i * X i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [w,mem_compl.mp hi]
  have d₄ : ∑ i ∈ q.I, (w i)⁻¹ * Y i = ∑ i ∈ q.I, (z i)⁻¹ * Y i :=
    sum_congr rfl fun i hi => by simp [w,hi]
  simp only [side,Bool.false_eq_true,ite_false,ite_true,compl_compl] at h g
  dsimp only [X,Y] at d₁ d₂ d₃ d₄
  rw [d₁,d₂] at h
  rw [d₃,d₄] at g
  refine ⟨q.eval w (E n 0 Q false),q.eval w (E n 0 Q true),_,_,q.lengths L hn ho 0 w,?_⟩
  simp only [q.eval_G L.shape hn,Bool.false_eq_true,ite_false,ite_true] at h g
  conv_lhs => rw [← sum_add_sum_compl q.I]
  conv_rhs => rw [← sum_add_sum_compl q.I]
  linear_combination (h-g)/2

theorem offsets (h : Dissects (OddFour.polygon n) P f)
    (hf : q.axis '' OddFour.polygon n = RegThree.frame n 1)
    (hn : 5≤n) (ho : Odd n) (hd : 2≤d) : ∃ a, ∀ i, q.a i = a := by
  obtain ⟨L⟩ := q.paired_model h hf
  exact q.centred hd (q.balance_of_model L hn ho)

theorem row (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (ha : ∀ i, q.a i = a) (j : ℕ) (hz : ∀ i, z i ≠ 0) (c : Bool) :
    (1 + 2 * ∑ i ∈ q.side c, z i) * q.eval z (G n j Q a false) +
    (1 + 2 * ∑ i ∈ (q.side c)ᶜ, (z i)⁻¹) * q.eval z (G n j Q a true) =
    mid n j - a*q.eval z (W n j Q false) - conj a*q.eval z (W n j Q true) := by
  have h := q.coordinate L hn ho j hz c
  simp_rw [ha,← sum_mul] at h
  simp only [q.eval_G L.shape hn,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  linear_combination h

#print axioms offsets
#print axioms row
end RegularDissection.EvenAngles.Pairs
