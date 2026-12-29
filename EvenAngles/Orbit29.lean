import EvenAngles.PairedModel29

/- §5. Index the chosen directions by integral vectors. Independence
   ensures that each such direction is reached only once. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}

def U (v : Fin d → ℤ) := ∏ i, q.rot i ^ v i
def mon (z : Fin d → ℂ) (v : Fin d → ℤ) := ∏ i, z i ^ v i

@[simp] theorem U_zero : q.U 0 = 1 := by simp [U]
@[simp] theorem mon_zero : mon z 0 = 1 := by simp [mon]

theorem U_val (v : Fin d → ℤ) : (q.U v : ℂ) = mon q.u v := by
  let ι : Circle →* ℂ := ⟨⟨fun y => ↑y,Circle.coe_one⟩,Circle.coe_mul⟩
  change ι (∏ i, q.rot i ^ v i) = _
  rw [map_prod]
  simp only [ι,MonoidHom.coe_mk,OneHom.coe_mk,Circle.coe_zpow,rot_coe,mon]

theorem U_inj : Injective q.U := by
  intro v w e
  have eq : q.U (v-w) = 1 := by
    simp only [U,Pi.sub_apply,zpow_sub,prod_mul_distrib,prod_inv_distrib]
    exact mul_inv_eq_one.mpr e
  apply sub_eq_zero.mp
  apply q.free _ 1 (by decide)
  rw [pow_one]
  exact (q.U_val _).symm.trans (by rw [eq,Circle.coe_one])

theorem U_step (v : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    q.U (v + Pi.single i a) = q.U v * q.rot i ^ a := by
  simp only [U,Pi.add_apply,zpow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro l _ h; simp [Pi.single_eq_of_ne h]
  · simp

theorem mon_step (hz : ∀ i, z i ≠ 0) (v : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    mon z (v + Pi.single i a) = mon z v * z i ^ a := by
  simp only [mon,Pi.add_apply,zpow_add₀ (hz _),prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro l _ h; simp [Pi.single_eq_of_ne h]
  · simp

def eval (z : Fin d → ℂ) (g : Circle → ℂ) := ∑ᶠ v, mon z v * g (q.U v)⁻¹

theorem finite_index (hg : HasFiniteSupport g) :
    HasFiniteSupport (fun v => g (q.U v)⁻¹) :=
  HasFiniteSupport.comp_of_injective (g:=fun v => (q.U v)⁻¹) (inv_injective.comp q.U_inj) hg

theorem finite_eval (z : Fin d → ℂ) (hg : HasFiniteSupport g) :
    HasFiniteSupport (fun v => mon z v * g (q.U v)⁻¹) :=
  (q.finite_index hg).fun_mul_right _

theorem eval_add (z : Fin d → ℂ) (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    q.eval z (fun y => g y + h y) = q.eval z g + q.eval z h := by
  simp only [eval,mul_add]
  exact finsum_add_distrib (q.finite_eval z hg) (q.finite_eval z hh)

theorem eval_sub (z : Fin d → ℂ) (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    q.eval z (fun y => g y - h y) = q.eval z g - q.eval z h := by
  simp only [eval,mul_sub]
  exact finsum_sub_distrib (q.finite_eval z hg) (q.finite_eval z hh)

theorem eval_sum (z : Fin d → ℂ) (I : Finset (Fin d)) {F : Fin d → Circle → ℂ}
    (hf : ∀ i, HasFiniteSupport (F i)) :
    q.eval z (fun y => ∑ i ∈ I, F i y) = ∑ i ∈ I, q.eval z (F i) := by
  simp only [eval,mul_sum]
  exact finsum_sum_comm _ _ fun i _ => q.finite_eval z (hf i)

theorem eval_mul (z : Fin d → ℂ) (a : ℂ) (g : Circle → ℂ) :
    q.eval z (fun y => a * g y) = a * q.eval z g := by
  rw [eval,eval,mul_finsum]
  exact finsum_congr fun _ => mul_left_comm .. 

theorem eval_step (hz : ∀ i, z i ≠ 0) (i : Fin d) (a : ℤ) (g : Circle → ℂ) :
    q.eval z (fun y => g (y * q.rot i ^ a)) = z i ^ a * q.eval z g := by
  unfold eval
  rw [← finsum_comp_equiv (Equiv.addRight (Pi.single i a)),mul_finsum]
  apply finsum_congr
  intro v
  rw [Equiv.coe_addRight,mon_step hz,q.U_step,mul_inv]
  dsimp only
  rw [inv_mul_cancel_right,
    mul_comm (mon z v),mul_assoc]

#print axioms eval_step
end RegularDissection.EvenAngles.Pairs
