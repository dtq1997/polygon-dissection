import EvenAngles.Shift

/- Adding coordinates without choosing a generic point of a variety.
   Multiplying each reciprocal sum by the new parameter gives a
   continuous function with nonzero value at zero. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Filter Topology
open scoped ComplexConjugate
variable {ι : Type} [DecidableEq ι] {s : Finset ι} {β w : ι → ℂ} {i j l : ι}

omit [DecidableEq ι] in
private theorem add_term {f : ℂ → ι → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hc : ∀ k ∈ s, ContDiffAt ℂ 1 (fun t => f t k) 0) (hn : ∀ k ∈ s, f 0 k ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), (a*t)⁻¹ + ∑ k ∈ s, (f t k)⁻¹ ≠ 0 := by
  have h : ContDiffAt ℂ 1 (fun t => ∑ k ∈ s, (f t k)⁻¹) 0 :=
    ContDiffAt.sum fun k hk => (hc k hk).inv (hn k hk)
  have h' : ContinuousAt (fun t => (1:ℂ) + (a*t)*(∑ k ∈ s, (f t k)⁻¹)) 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul h.continuousAt)
  filter_upwards [eventually_mem_nhdsWithin,
    (h'.eventually_ne (y:=0) (by simp)).filter_mono nhdsWithin_le_nhds] with t ht he
  intro e
  apply he
  have eq := congrArg ((a*t)*·) e
  rwa [mul_add,mul_inv_cancel₀ (mul_ne_zero ha (show t ≠ 0 from ht)),mul_zero] at eq

theorem Seed.insert (h : Seed s β w) (hi : i ∈ s) (hj : j ∈ s) (hl : l ∉ s)
    (d : β j ≠ β i) (hn : ∀ k, β k ≠ 0) :
    ∃ v, Seed (insert l s) β v := by
  let u := fun t => shift β w i j (-t) (-(β l*t))
  have hz (k : ι) : u 0 k = w k := by simp [u]
  have hc (k : ι) : ContDiffAt ℂ 1 (fun t => u t k) 0 :=
    shift_smooth (x:=fun t => -t) (y:=fun t => -(β l*t)) (by fun_prop) (by fun_prop) _ _ _ _ _
  have hv (k : ι) (hk : k ∈ s) : u 0 k ≠ 0 := by rw [hz]; exact h.nz k hk
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ k ∈ s, u t k ≠ 0 := by
    rw [eventually_all_finset]
    exact fun k hk => ((hc k).continuousAt.eventually_ne (hv k hk)).filter_mono nhdsWithin_le_nhds
  have h₁ := add_term (a:=1) one_ne_zero (fun k (_ : k ∈ s) => hc k) hv
  have h₂ := add_term (s:=s) (f:=fun t k => β k * u t k) (hn l)
    (fun k _ => contDiffAt_const.mul (hc k)) (fun k hk => mul_ne_zero (hn k) (hv k hk))
  obtain ⟨t,ht,hu,hq,hr⟩ := (eventually_mem_nhdsWithin.and (he.and (h₁.and h₂))).exists
  let v : ι → ℂ := fun k => if k=l then t else u t k
  have h₀ : v l = t := by simp [v]
  have hh (k : ι) (hk : k ∈ s) : v k = u t k := ite_eq_right (by rintro rfl; exact hl hk)
  have hx := shift_sum h hi hj d (-t) (-(β l*t))
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl|hm
    · rw [h₀]
      exact ht
    · rw [hh k hm]
      exact hu k hm
  · rw [sum_insert hl,h₀,sum_congr rfl hh,show ∑ k ∈ s, u t k = -t from hx.1,add_neg_cancel]
  · rw [sum_insert hl,h₀,sum_congr (s₁:=s) (s₂:=s) (g:=fun k => β k * u t k) rfl
        (fun k hk => by rw [hh k hk]),show ∑ k ∈ s, β k * u t k = -(β l*t) from hx.2,add_neg_cancel]
  · rw [sum_insert hl,h₀,sum_congr (s₁:=s) (s₂:=s) (g:=fun k => (u t k)⁻¹) rfl
        (fun k hk => by rw [hh k hk])]
    simpa using hq
  · rw [sum_insert hl,h₀,sum_congr (s₁:=s) (s₂:=s) (g:=fun k => (β k*u t k)⁻¹) rfl
        (fun k hk => by rw [hh k hk])]
    exact hr

#print axioms Seed.insert
end RegularDissection.EvenAngles
