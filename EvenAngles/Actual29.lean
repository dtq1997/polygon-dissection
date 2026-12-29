import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import RegularDissection.Basic
import RegThree.Transfer
import EvenAngles.Degrees29

/- The angles in the statement come from the linear parts of the actual
   placements. In particular the translation is removed before testing
   whether two placements have the same orientation. -/
noncomputable section
open Pentagon Finset
open scoped ComplexConjugate
namespace RegularDissection.EvenAngles

def relative {k : ℕ} (f : Fin k → Plane ≃ᵢ Plane) (θ : ℝ) : Prop :=
  ∃ i j : Fin k, ∀ x, f j x - f j 0 = linearRotate θ (f i x - f i 0)

def independent {d : ℕ} (θ : Fin d → ℝ) : Prop :=
  ∀ z : Fin d → ℤ, ∀ r : ℚ,
    (∑ i, (z i:ℝ)*θ i) = 2*Real.pi*(r:ℝ) → z=0

structure Placement (f : Plane ≃ᵢ Plane) where
  u : Circle
  rev : Bool
  act : ∀ z : ℂ, complexToPlane.symm (f (complexToPlane z) - f 0) =
    (u:ℂ) * (if rev then conj z else z)

namespace Placement
theorem exists_of_iso (f : Plane ≃ᵢ Plane) : Nonempty (Placement f) := by
  obtain ⟨u,b,h⟩ := RegThree.iso_form ((RegThree.coords.symm.trans f).trans RegThree.coords)
  change ∀ z : ℂ, complexToPlane.symm (f (complexToPlane z)) =
    complexToPlane.symm (f (complexToPlane 0)) + (u:ℂ) * (if b then conj z else z) at h
  refine ⟨u,b,fun z => ?_⟩
  rw [map_sub,h,map_zero,add_sub_cancel_left]

variable {k d : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (p : ∀ i, Placement (f i))

def positive : Finset (Fin k) := univ.filter fun i => (p i).rev = false

theorem orientation (i j : Fin k) :
    (j ∈ positive p ↔ i ∈ positive p) ↔ (p j).rev = (p i).rev := by
  simp only [positive,mem_filter,mem_univ,true_and]
  cases (p i).rev <;> cases (p j).rev <;> decide

theorem relative_iff (θ : ℝ) : relative f θ ↔
    ∃ i j, (p j).rev = (p i).rev ∧ (p j).u = Circle.exp θ * (p i).u := by
  have test (i j : Fin k) (z : ℂ) :
      (f j (complexToPlane z) - f j 0 =
          linearRotate θ (f i (complexToPlane z) - f i 0)) ↔
      ((p j).u:ℂ) * (if (p j).rev then conj z else z) =
        ((Circle.exp θ * (p i).u : Circle) : ℂ) * (if (p i).rev then conj z else z) := by
    rw [← complexToPlane.symm.injective.eq_iff,linearRotate]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      rotation_apply,Circle.coe_mul]
    rw [(p j).act,(p i).act,mul_assoc]
  constructor
  · rintro ⟨i,j,h⟩
    have e (z : ℂ) := (test i j z).mp (h _)
    have a : (p j).u = Circle.exp θ * (p i).u := Circle.ext (by simpa using e 1)
    refine ⟨i,j,?_,a⟩
    have w := e Complex.I
    rw [← a] at w
    have m := mul_left_cancel₀ (Circle.coe_ne_zero _) w
    have ne : -Complex.I ≠ Complex.I := by
      intro he
      have := congrArg Complex.im he
      norm_num at this
    cases hi : (p i).rev <;> cases hj : (p j).rev <;> simp [hi,hj,ne,ne.symm] at m ⊢
  · rintro ⟨i,j,hb,hu⟩
    refine ⟨i,j,fun x => ?_⟩
    obtain ⟨z,rfl⟩ := complexToPlane.surjective x
    rw [test,hb,hu]

def arg (i : Fin k) : ℝ := Complex.arg (p i).u

theorem difference {θ : ℝ} (h : relative f θ) :
    ∃ j i, (j ∈ positive p ↔ i ∈ positive p) ∧ ∃ r : ℚ,
      θ - (arg p j - arg p i) = 2*Real.pi*(r:ℝ) := by
  obtain ⟨i,j,hb,hu⟩ := (relative_iff p θ).mp h
  refine ⟨j,i,(orientation p i j).mpr hb,?_⟩
  have e : Circle.exp (θ + arg p i) = Circle.exp (arg p j) := by
    rw [Circle.exp_add,arg,arg,Circle.exp_arg,Circle.exp_arg,hu]
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp e
  exact ⟨m,by push_cast; linarith⟩

theorem bound {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {θ : Fin d → ℝ} {L : ℝ →ₗ[ℚ] ℝ} (red : Support.reduces L)
    (a : Fin k → K) (pos : 0<k) (ha : ∀ i, a i ≠ 0)
    {star : K → K} (hne : ∀ x, x ≠ 0 → star x ≠ 0)
    (eq : Support.product (positive p) (L ∘ arg p) a star =
          Support.product (positive p)ᶜ (L ∘ arg p) a star)
    (hr : ∀ i, relative f (θ i)) (hi : independent θ) : 2*(d+1) ≤ k :=
  Support.angle_bound red _ _ _ pos ha hne eq hi (fun i => difference p (hr i))

#print axioms exists_of_iso
#print axioms relative_iff
#print axioms difference
#print axioms bound
end Placement
end RegularDissection.EvenAngles
