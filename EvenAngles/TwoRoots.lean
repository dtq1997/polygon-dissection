import EvenAngles.Side
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.QuadraticDiscriminant

/- Six tiles with two half-turn pairs of the same orientation. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Complex

private theorem sqroot (z : ℂ) : ∃ w, z = w*w := by
  by_cases h : z = 0
  · exact ⟨0,by simp [h]⟩
  refine ⟨exp (log z / 2),?_⟩
  rw [← exp_add,add_halves,exp_log h]

def factor (x y : ℂ) := 1 + 2*x + 2*y + x*y

theorem both_factors {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a ≠ 1) (hb' : b ≠ 1) :
    ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ factor x y = 0 ∧ factor (a*x) (b*y) = 0 := by
  let A := 2*a*(1-b)
  let B := 1+4*a-4*b-a*b
  let C := 2*(1-b)
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) (sub_ne_zero.mpr hb'.symm)
  obtain ⟨w,hw⟩ := sqroot (discrim A B C)
  let x := (-B+w)/(2*A)
  have h : (1+2*a*x)*(2+x) - b*(1+2*x)*(2+a*x) = 0 := by
    have hh := (quadratic_eq_zero_iff hA hw x).mpr (Or.inl rfl)
    unfold A B C at hh
    linear_combination hh
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha'.symm
  have h0 : x ≠ 0 := by
    intro e
    rw [e] at h
    apply hb'
    linear_combination -h/2
  have h1 : 2+x ≠ 0 := by
    intro e
    have he : x = -2 := by linear_combination e
    rw [he] at h
    apply mul_ne_zero hb hn
    linear_combination h/6
  have h2 : 1+2*x ≠ 0 := by
    intro e
    have he : x = -1/2 := by linear_combination e/2
    rw [he] at h
    apply hn
    linear_combination 2*h/3
  refine ⟨x,-(1+2*x)/(2+x),h0,div_ne_zero (neg_ne_zero.mpr h2) h1,?_,?_⟩
  · unfold factor
    field_simp
    ring
  · unfold factor
    field_simp
    linear_combination h

#print axioms both_factors
end RegularDissection.EvenAngles
