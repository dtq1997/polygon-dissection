import EvenAngles.Mixed29

/- §6.2. Once the first moments of all directed edge displacements
   vanish, summing the second moments contradicts the outer frame. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open Finset RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n 2 f)
  {Q : Set ℂ} {a : ℂ} {c : Bool}

open Function

theorem nonzero_outer (hn : 5≤n) :
    (∑ᶠ y, outer n 0 2 y / (2*rayDir n 0)) ≠ 0 := by
  have hp : 0<n := by omega
  obtain ⟨hf,e⟩ := indicator_count hp
  have hn' : HasFiniteSupport (fun y => indicator n (-y)) :=
    HasFiniteSupport.comp_of_injective (g:=Neg.neg) (f:=indicator n) neg_injective hf
  have u : (∑ᶠ y, indicator n (-y)) = n :=
    by rw [← e,← finsum_comp_equiv (Equiv.neg Circle) (f:=indicator n)]; rfl
  have h₂ : root n ^ 2 ≠ 1 :=
    (root_primitive hp).pow_ne_one_of_pos_of_lt (by decide) (by omega)
  simp only [outer,pow_zero,one_pow,zero_add,pow_one,neg_sq,one_mul,div_eq_mul_inv]
  rw [← finsum_mul,← mul_finsum,finsum_add_distrib hf hn',e,u]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₂)
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hp.ne')))
    (inv_ne_zero (mul_ne_zero two_ne_zero (rayDir_ne hn 0)))

theorem mixed_sum (L : Model n Q q.b q.mult q.tr) (hn : 5≤n)
    (ha : ∀ i, q.a i = a) {i l : Fin 2} (hi : q.I = {i}) (hl : q.Iᶜ = {l}) (hne : i ≠ l)
    (hw : ∀ b, ∑ᶠ y, W n 0 Q b y = 0) : False := by
  obtain ⟨h,e⟩ := q.mixed_vanish L hn ha hi hl hne
  have eq (b : Bool) : (∑ᶠ y, G n 0 Q a b y) = ∑ᶠ y, E n 0 Q b y := by
    unfold G
    rw [finsum_sub_distrib (finite_E L.shape hn 0 b)
      ((finite_W L.shape hn 0 b).fun_mul_right (fun _ => if b then conj a else a)),
      ← mul_finsum,hw,mul_zero,sub_zero]
  have hf (b : Bool) (r : Circle) : HasFiniteSupport (fun y => G n 0 Q a b (y*r)) :=
    HasFiniteSupport.comp_of_injective (g:=fun y => y*r) (fun _ _ e => mul_right_cancel e)
      (finite_G L.shape hn 0 a b)
  have move (b : Bool) (r : Circle) : (∑ᶠ y, G n 0 Q a b (y*r)) = ∑ᶠ y, E n 0 Q b y :=
    by rw [← eq b,← finsum_comp_equiv (Equiv.mulRight r) (f:=G n 0 Q a b)]; rfl
  apply nonzero_outer hn
  simp_rw [← e]
  rw [finsum_add_distrib (finite_E L.shape hn 0 false) (finite_E L.shape hn 0 true),
    ← move false (q.rot i),← move true (q.rot l)⁻¹,← finsum_add_distrib (hf _ _) (hf _ _)]
  simp [h]

#print axioms mixed_sum
end RegularDissection.EvenAngles.Pairs
