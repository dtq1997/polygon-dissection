import EvenAngles.Six
import Mathlib.RingTheory.RootsOfUnity.Complex

/- The two signed rows in §5.1 have one common offset, for any d≥2. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Filter Topology
open scoped ComplexConjugate
variable {d : ℕ}

theorem cancel_offset {A : ℂ}
    (h : ∀ τ : ℂ, τ ≠ 0 → ∃ W V : ℂ, W+V=1 ∧ τ*A*W=τ⁻¹*conj A*V) :
    A = 0 := by
  by_contra ha
  have hc : conj A ≠ 0 := by simpa using ha
  let z := -conj A / A
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) ha
  let τ := Complex.exp (Complex.log z / 2)
  have ht : τ ≠ 0 := Complex.exp_ne_zero _
  have hs : τ*τ*A = -conj A := by
    unfold τ
    rw [← Complex.exp_add,add_halves,Complex.exp_log hz,div_mul_cancel₀ _ ha]
  obtain ⟨W,V,hw,he⟩ := h τ ht
  have eq := congrArg (τ*·) he
  simp only [← mul_assoc,mul_inv_cancel₀ ht,one_mul,hs] at eq
  apply hc
  linear_combination -eq - conj A * hw

theorem same_offset {a : Fin d → ℂ} (hd : 2 ≤ d)
    (h : ∀ t : Fin d → ℂ, (∀ i, ‖t i‖ = 1) → ∑ i, t i = 0 →
       ∑ i, a i * t i = 0) : ∀ i j, a i = a j := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  let t (i : Fin d) := ζ^i.val
  have ht : ∀ i, ‖t i‖ = 1 := fun i => by
    unfold t
    rw [norm_pow,hζ.norm'_eq_one (by omega),one_pow]
  have hz : ∑ i, t i = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ζ^i)]
    exact hζ.geom_sum_eq_zero hd
  intro i j
  by_cases hij : i=j
  · rw [hij]
  have hn : t i ≠ t j := fun e => hij (Fin.ext (hζ.pow_inj i.isLt j.isLt e))
  let σ := Equiv.swap i j
  have h₁ := h t ht hz
  have h₂ := h (fun k => t (σ k)) (fun k => ht (σ k)) ((Equiv.sum_comp σ t).trans hz)
  have e : ∑ k, (a k*t k - a k*t (σ k)) = 0 := by
    rw [sum_sub_distrib,h₁,h₂,sub_zero]
  rw [sum_eq_add_of_mem i j (mem_univ _) (mem_univ _) hij] at e
  · simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right] at e
    exact mul_right_cancel₀ (sub_ne_zero.mpr hn) (by linear_combination e)
  · intro k _ hk
    simp [σ,Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

#print axioms cancel_offset
#print axioms same_offset
end RegularDissection.EvenAngles
