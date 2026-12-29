import EvenAngles.TwoRoots

/- Evaluate the first free variable at t times its prescribed value.
   This single limit replaces cancellation in two Laurent rings. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Filter Topology

theorem cancel_pair {E F : ℂ → ℂ} {x y σ : ℂ} (hx : x≠0) (hy : y≠0) (hσ : σ^2=1)
    (he : ContinuousAt E 1) (hf : ContinuousAt F 1)
    (h : ∀ t : ℂ, t ≠ 0 → (t*x + σ*y)*E t = ((t*x)⁻¹ + σ*y⁻¹)*F t) :
    x*y*E 1 = σ*F 1 := by
  have hz : ∀ᶠ t in 𝓝[≠] (1:ℂ), t*x+σ*y ≠ 0 := by
    by_cases hd : 1*x+σ*y = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      intro hh
      exact (show t ≠ 1 from ht) (mul_right_cancel₀ hx (by linear_combination hh - hd))
    have hc : ContinuousAt (fun t : ℂ => t*x+σ*y) 1 := by fun_prop
    exact (hc.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have eq : (fun t => t*x*y*E t) =ᶠ[𝓝[≠] (1:ℂ)] fun t => σ*F t := by
    filter_upwards [hz,(eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)).filter_mono
      nhdsWithin_le_nhds] with t ht h0
    have hu : t*x*y*((t*x)⁻¹ + σ*y⁻¹) = (t*x + σ*y)*σ := by
      have ht' := mul_ne_zero h0 hx
      rw [mul_add,mul_right_comm (t*x) y,mul_inv_cancel₀ ht',one_mul]
      rw [mul_assoc (t*x) y,← mul_assoc y σ,mul_right_comm y σ,mul_inv_cancel₀ hy,one_mul]
      linear_combination -y*hσ
    apply mul_left_cancel₀ ht
    linear_combination t*x*y*(h t h0) + F t*hu
  have h₁ : ContinuousAt (fun t => t*x*y*E t) 1 := by fun_prop
  have h₂ : ContinuousAt (fun t => σ*F t) 1 := by fun_prop
  have heq := tendsto_nhds_unique_of_eventuallyEq
    (h₁.tendsto.mono_left nhdsWithin_le_nhds) (h₂.tendsto.mono_left nhdsWithin_le_nhds) eq
  simpa using heq

/-- With one pair of each orientation the two areas add to zero.
    Only the value of the sum of the two area moments is needed. -/
theorem opposite {E F : ℂ → ℂ} (he : ContinuousAt E 1) (hf : ContinuousAt F 1)
    (h : ∀ t : ℂ, t ≠ 0 →
      (1+2*t)*E t + (1+2)*F t = (1+2)*E t + (1+2*t⁻¹)*F t) :
    E 1 + F 1 = 0 := by
  have e := cancel_pair (x:=1) (y:=1) (σ:=-1) one_ne_zero one_ne_zero (by norm_num) he hf
    (fun t ht => by simp only [mul_one,inv_one]; linear_combination (h t ht)/2)
  linear_combination e

#print axioms cancel_pair
#print axioms opposite
end RegularDissection.EvenAngles
