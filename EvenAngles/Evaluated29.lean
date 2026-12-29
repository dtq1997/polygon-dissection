import EvenAngles.Selected29

/- The evaluated length and coordinate equations from §5.1.
   At this stage every pair may have its own offset. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}

variable {Q : Set ℂ}

theorem finite_family {F : Fin d → Circle → ℂ}
    (hf : ∀ i, HasFiniteSupport (F i)) (I : Finset (Fin d)) :
    HasFiniteSupport (fun y => ∑ i ∈ I, F i y) := by
  induction I using Finset.induction_on with
  | empty => simp [HasFiniteSupport,Function.support]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (hf i).fun_add ih

theorem finite_move (hg : HasFiniteSupport g) (u : Circle) :
    HasFiniteSupport (fun y => 2 * g (y*u)) :=
  (HasFiniteSupport.comp_of_injective (g:=fun y => y*u)
    (fun _ _ e => mul_right_cancel e) hg).fun_mul_right _

theorem lengths (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n) (j : ℕ)
    (z : Fin d → ℂ) : q.eval z (W n j Q false) + q.eval z (W n j Q true) = 1 := by
  rw [← q.eval_add z (finite_W L.shape hn j false) (finite_W L.shape hn j true)]
  simp_rw [q.pair_first L hn]
  exact q.selected_first hn ho j z

theorem eval_G (hp : Region Q) (hn : 5≤n) (j : ℕ) (z : Fin d → ℂ) (a : ℂ) (c : Bool) :
    q.eval z (G n j Q a c) = q.eval z (E n j Q c) -
      (if c then conj a else a)*q.eval z (W n j Q c) := by
  rw [← q.eval_mul,← q.eval_sub z (finite_E hp hn j c)
    ((finite_W hp hn j c).fun_mul_right (fun _ => if c then conj a else a))]
  rfl

theorem coordinate (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n) (j : ℕ)
    (hz : ∀ i, z i ≠ 0) (c : Bool) :
    q.eval z (E n j Q false) + q.eval z (E n j Q true) +
    2 * ((∑ i ∈ q.side c, z i * q.eval z (G n j Q (q.a i) false)) +
      (∑ i ∈ (q.side c)ᶜ, (z i)⁻¹ * q.eval z (G n j Q (q.a i) true))) = mid n j := by
  let A := fun i y => 2 * G n j Q (q.a i) false (y*q.rot i)
  let B := fun i y => 2 * G n j Q (q.a i) true (y*(q.rot i)⁻¹)
  have ha (i) : HasFiniteSupport (A i) := finite_move (finite_G L.shape hn j _ _) _
  have hb (i) : HasFiniteSupport (B i) := finite_move (finite_G L.shape hn j _ _) _
  have eq : (fun y => (E n j Q false y + E n j Q true y) +
      ((∑ i ∈ q.side c, A i y) + (∑ i ∈ (q.side c)ᶜ, B i y))) =
      (fun y => outer n j 2 y / (2*rayDir n j)) := funext (q.pair_second L hn j c)
  have e := congrArg (q.eval z) eq
  have hf := finite_E L.shape hn j
  have g (i) : q.eval z (A i) = 2*(z i * q.eval z (G n j Q (q.a i) false)) := by
    unfold A
    rw [q.eval_mul]
    simpa using congrArg (fun x : ℂ => 2*x) (q.eval_step hz i 1 (G n j Q (q.a i) false))
  have h (i) : q.eval z (B i) = 2*((z i)⁻¹ * q.eval z (G n j Q (q.a i) true)) := by
    unfold B
    rw [q.eval_mul]
    simpa using congrArg (fun x : ℂ => 2*x) (q.eval_step hz i (-1) (G n j Q (q.a i) true))
  rw [q.selected_second hn ho,q.eval_add z ((hf false).fun_add (hf true))
      ((finite_family ha (q.side c)).fun_add (finite_family hb (q.side c)ᶜ)),
    q.eval_add z (hf false) (hf true),q.eval_add z (finite_family ha _) (finite_family hb _),
    q.eval_sum z _ ha,q.eval_sum z _ hb] at e
  simp_rw [g,h,← Finset.mul_sum,← mul_add] at e
  exact e

#print axioms coordinate
end RegularDissection.EvenAngles.Pairs
