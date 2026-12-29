import EvenAngles.Same29

/- §6.2. Subtraction makes the contribution of the two pairs invariant
   under a rotation of infinite order. It vanishes by finite support. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open Finset RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n 2 f)
  {Q : Set ℂ} {a : ℂ} {c : Bool}

open Function

theorem distinct_powers {i l : Fin 2} (hne : i ≠ l) :
    Injective (fun m : ℕ => (q.rot l / q.rot i) ^ m) := by
  let v : ℕ → Fin 2 → ℤ := fun m : ℕ => Pi.single l (m:ℤ) + Pi.single i (-(m:ℤ))
  have hv (m : ℕ) : q.U (v m) = (q.rot l / q.rot i)^m := by
    have h : q.U (Pi.single l (m:ℤ)) = q.rot l ^ m := by simpa using q.U_step 0 l m
    unfold v
    rw [q.U_step,h,zpow_neg,zpow_natCast,div_pow,div_eq_mul_inv]
  intro m r e
  have h := congrFun (q.U_inj ((hv m).trans (e.trans (hv r).symm))) l
  simpa [v,Pi.single_eq_of_ne hne.symm] using h

theorem invariant_zero {H : Circle → ℂ} (hf : HasFiniteSupport H)
    {r : Circle} (hr : Injective (fun m : ℕ => r^m)) (eh : ∀ y, H (y*r) = H y) (y : Circle) :
    H y = 0 := by
  have h (m : ℕ) : H (y*r^m) = H y := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,← mul_assoc,eh,ih]
  by_contra ne
  have hi : Injective (fun m : ℕ => y*r^m) := fun _ _ eq => hr (mul_left_cancel eq)
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨m,rfl⟩
  exact fun e => ne ((h m).symm.trans e)

theorem mixed_vanish (L : Model n Q q.b q.mult q.tr) (hn : 5≤n)
    (ha : ∀ i, q.a i = a) {i l : Fin 2} (hi : q.I = {i}) (hl : q.Iᶜ = {l}) (hne : i ≠ l) :
    (∀ y, G n 0 Q a false (y*q.rot i) + G n 0 Q a true (y*(q.rot l)⁻¹) = 0) ∧
    (∀ y, E n 0 Q false y + E n 0 Q true y = outer n 0 2 y / (2*rayDir n 0)) := by
  let A := G n 0 Q a false
  let B := G n 0 Q a true
  let H := fun y => A (y*q.rot i) + B (y*(q.rot l)⁻¹)
  have hf : HasFiniteSupport H :=
    (HasFiniteSupport.comp_of_injective (g:=fun y => y*q.rot i) (fun _ _ e => mul_right_cancel e)
      (finite_G L.shape hn 0 a false)).fun_add
    (HasFiniteSupport.comp_of_injective (g:=fun y => y*(q.rot l)⁻¹) (fun _ _ e => mul_right_cancel e)
      (finite_G L.shape hn 0 a true))
  have eq (y) := q.pair_second L hn 0 false y
  have eq' (y) := q.pair_second L hn 0 true y
  simp only [side,Bool.false_eq_true,ite_false,ite_true,compl_compl] at eq eq'
  simp only [hl] at eq eq'
  simp only [ha,hi,sum_singleton] at eq eq'
  have zero (y) : H y = 0 := by
    apply invariant_zero hf (q.distinct_powers hne) _ y
    intro t
    unfold H A B
    rw [show t * (q.rot l / q.rot i) * q.rot i = t*q.rot l by rw [mul_assoc,div_mul_cancel],
      show t * (q.rot l / q.rot i) * (q.rot l)⁻¹ = t*(q.rot i)⁻¹ by
        rw [mul_assoc,div_eq_mul_inv,mul_right_comm (q.rot l),mul_inv_cancel,one_mul]]
    linear_combination (eq' t - eq t)/2
  refine ⟨zero,fun y => ?_⟩
  have z := zero y
  unfold H A B at z
  linear_combination eq y - 2*z

#print axioms mixed_vanish
end RegularDissection.EvenAngles.Pairs
