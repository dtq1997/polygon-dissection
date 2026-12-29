import EvenAngles.Vanishing
import Mathlib.Tactic.Ring

/- A three-coordinate solution for the constant terms of §7.
   All coefficients have modulus one. Only their cubes must be
   distinct, not algebraically independent. -/
noncomputable section
namespace RegularDissection.EvenAngles
open scoped ComplexConjugate
open Finset

private theorem inv_sum {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x+y+z=0) (he : x^3 ≠ y^3) : x⁻¹ + y⁻¹ + z⁻¹ ≠ 0 := by
  intro hi
  field_simp at hi
  apply he
  linear_combination (x-y)*(x+y)*h - (x-y)*hi

theorem triple {a b c : ℂ}
    (ha : a * conj a = 1) (hb : b * conj b = 1) (hc : c * conj c = 1)
    (hab : a^3 ≠ b^3) (hbc : b ≠ c) (hca : c ≠ a) :
    (b-c)⁻¹ + (c-a)⁻¹ + (a-b)⁻¹ ≠ 0 ∧
    (a*(b-c))⁻¹ + (b*(c-a))⁻¹ + (c*(a-b))⁻¹ ≠ 0 := by
  have h1 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
  have h2 : b ≠ 0 := left_ne_zero_of_mul_eq_one hb
  have h3 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have hx := sub_ne_zero.mpr hbc
  have hy := sub_ne_zero.mpr hca
  have hz : a-b ≠ 0 := sub_ne_zero.mpr (fun h => hab (by rw [h]))
  have e₁ : a*(b-c) = -(a*b*c) * conj (b-c) := by
    rw [map_sub]
    linear_combination a*c*hb - a*b*hc
  have e₂ : b*(c-a) = -(a*b*c) * conj (c-a) := by
    rw [map_sub]
    linear_combination a*b*hc - b*c*ha
  have hn : (b-c)^3 ≠ (c-a)^3 := by
    intro e
    have e' : (a*(b-c))^3 = (b*(c-a))^3 := by
      rw [e₁,e₂,mul_pow,mul_pow,← map_pow,← map_pow,e]
    rw [mul_pow,mul_pow,e] at e'
    exact hab (mul_right_cancel₀ (pow_ne_zero _ hy) e')
  refine ⟨inv_sum hx hy hz (by ring) hn,
    inv_sum (mul_ne_zero h1 hx) (mul_ne_zero h2 hy) (mul_ne_zero h3 hz) (by ring) ?_⟩
  rw [e₁,e₂,mul_pow,mul_pow,← map_pow,← map_pow]
  exact fun e => hn ((starRingEnd ℂ).injective (mul_left_cancel₀
    (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 h2) h3))) e))

variable {ι : Type} {s : Finset ι} {β w : ι → ℂ}

structure Seed (s : Finset ι) (β w : ι → ℂ) : Prop where
  nz : ∀ i ∈ s, w i ≠ 0
  zero : ∑ i ∈ s, w i = 0
  zero' : ∑ i ∈ s, β i * w i = 0
  inv : ∑ i ∈ s, (w i)⁻¹ ≠ 0
  inv' : ∑ i ∈ s, (β i * w i)⁻¹ ≠ 0

theorem initial [DecidableEq ι] (hu : ∀ i, β i * conj (β i) = 1)
    (hd : Function.Injective (fun i => β i ^ 3))
    {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ w, Seed {i,j,k} β w := by
  have inj : Function.Injective β := fun _ _ h => hd (congrArg (· ^ 3) h)
  have hbc := inj.ne jk
  have hca := inj.ne ik.symm
  obtain ⟨ha,hb⟩ := triple (hu i) (hu j) (hu k) (hd.ne ij) hbc hca
  refine ⟨fun l => if l=i then β j-β k else if l=j then β k-β i else β i-β j,
    ?_,?_,?_,?_,?_⟩
  · intro l _
    split_ifs
    · exact sub_ne_zero.mpr hbc
    · exact sub_ne_zero.mpr hca
    · exact sub_ne_zero.mpr (inj.ne ij)
  · simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]
  · simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]
    ring
  · simpa [ij,ik,jk,ij.symm,ik.symm,jk.symm,add_assoc] using ha
  · simpa [ij,ik,jk,ij.symm,ik.symm,jk.symm,add_assoc] using hb

#print axioms initial
end RegularDissection.EvenAngles
