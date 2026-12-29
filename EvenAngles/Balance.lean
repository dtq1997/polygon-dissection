import EvenAngles.Offset

/- Subtract the original and reflected first moments for ONE side.
   The orientation sign of a pair is absorbed into z and its inverse:
   both z and z⁻¹ change sign. This is a bijective change of variables. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset
open scoped ComplexConjugate
variable {d : ℕ}

def balance (a : Fin d → ℂ) : Prop :=
  ∀ z : Fin d → ℂ, (∀ i, z i ≠ 0) →
    ∃ E F W V : ℂ, W+V=1 ∧
      ∑ i, z i * (E - a i*W) = ∑ i, (z i)⁻¹ * (F - conj (a i)*V)

theorem balance.constant {a : Fin d → ℂ} (h : balance a) (hd : 2 ≤ d) :
    ∀ i j, a i = a j := by
  apply same_offset hd
  intro t hu hz
  apply cancel_offset
  intro τ ht
  have hn (i : Fin d) : τ*t i ≠ 0 := mul_ne_zero ht
    (fun e => by simpa [e] using hu i)
  obtain ⟨E,F,W,V,hw,he⟩ := h (fun i => τ*t i) hn
  have e₁ : ∑ i, τ*t i * (E-a i*W) =
      τ*(∑ i, t i)*E - τ*(∑ i, a i * t i)*W := by
    rw [mul_sum,sum_mul,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have e₂ : ∑ i, (τ*t i)⁻¹ * (F-conj (a i)*V) =
      τ⁻¹*conj (∑ i, t i)*F - τ⁻¹*conj (∑ i, a i * t i)*V := by
    rw [map_sum,map_sum,mul_sum,sum_mul,mul_sum,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_mul,mul_inv_rev,Complex.inv_eq_conj (hu i)]
    ring
  rw [e₁,e₂,hz,map_zero] at he
  exact ⟨W,V,hw,by linear_combination -he⟩

#print axioms balance.constant
end RegularDissection.EvenAngles
