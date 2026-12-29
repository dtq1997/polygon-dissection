import EvenAngles.NoArea29

/- §4.3. Taking odd powers preserves each vanished pair. At nonzero
   differences only one ordered pair of degrees contributes. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset Series
open scoped ComplexConjugate
variable {k d n : ℕ} {I : Finset (Fin k)} {g : Fin k → ℝ}
  {a : Fin k → ℂ} {θ : Fin d → ℝ} {S : Finset ℝ}

theorem power_off (hs : separates S) (f : ℝ → ℂ) (hn : 0<n) (z : ℝ) (hz : z ≠ 0) :
    coeff S (fun x => f x ^ n) (fun x => conj (f x ^ n)) z =
      (coeff S f (fun x => conj (f x)) z)^n := by
  by_cases h : ∃ i ∈ S, ∃ j ∈ S, i-j=z
  · obtain ⟨i,hi,j,hj,rfl⟩ := h
    rw [at_pair hs _ _ hi hj (sub_ne_zero.mp hz),at_pair hs _ _ hi hj (sub_ne_zero.mp hz),
      map_pow,mul_pow]
  have zero (u v : ℝ → ℂ) : coeff S u v z = 0 := by
    by_contra bad
    exact h (realized bad)
  rw [zero,zero,zero_pow hn.ne']

theorem phase_diag (f : ℝ → ℂ) (hf : ∀ x ∈ S, ‖f x‖ = 1) :
    coeff S f (fun x => conj (f x)) 0 = (S.card:ℂ) := by
  rw [diagonal]
  have e : (∑ x ∈ S, f x * conj (f x)) = ∑ _x ∈ S, (1:ℂ) := by
    apply sum_congr rfl
    intro x hx
    have nz : f x ≠ 0 := norm_ne_zero_iff.mp (by rw [hf x hx]; exact one_ne_zero)
    rw [← Complex.inv_eq_conj (hf x hx),mul_inv_cancel₀ nz]
  rw [e]
  simp

namespace Sharp

theorem unit_weight (h : Sharp I g a θ) (ha : ∀ i, ‖a i‖ = 1)
    (x : ℝ) (hx : x ∈ live I g a) : ‖weight I g a x‖ = 1 := by
  obtain ⟨i,_,_,_,e⟩ := singleton h.nz h.cost hx
  rw [e,ha]

theorem pow_weight (h : Sharp I g a θ) (ho : Odd n) (x : ℝ) :
    weight I g (fun i => a i ^ n) x = (weight I g a x)^n := by
  by_cases hx : x ∈ I.image g
  · rw [← partition I g a] at hx
    rcases mem_union.mp hx with live'|dead'
    · obtain ⟨i,_,_,e,u⟩ := singleton h.nz h.cost live'
      rw [u,weight,e,sum_singleton]
    obtain ⟨i,j,ne,e,v⟩ := opposite h.nz h.cost dead'
    rw [(mem_filter.mp dead').2,zero_pow ho.pos.ne',weight,e,sum_pair ne,v,ho.neg_pow,add_neg_cancel]
  have empty : I.filter (fun i => g i = x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hx (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  simp [weight,empty,ho.pos.ne']

theorem pow_live (h : Sharp I g a θ) (ho : Odd n) :
    live I g (fun i => a i ^ n) = live I g a := by
  ext x
  simp only [live,mem_filter,h.pow_weight ho,Ne,pow_eq_zero_iff ho.pos.ne']

theorem pow_terms (h : Sharp I g a θ) (ho : Odd n) :
    terms I g (fun i => a i ^ n) =
      ∑ x ∈ live I g a, AddMonoidAlgebra.single x ((weight I g a x)^n) := by
  rw [collect,h.pow_live ho]
  simp_rw [h.pow_weight ho]

theorem product_power (h : Sharp I g a θ) (ho : Odd n) (ha : ∀ i, ‖a i‖ = 1) (z : ℝ) :
    product I g (fun i => a i ^ n) conj z =
      if z=0 then ((live I g a).card:ℂ) else (product I g a conj z)^n := by
  rw [product,h.pow_live ho]
  have e : weight I g (fun i => a i ^ n) = fun x => weight I g a x ^ n := funext (h.pow_weight ho)
  rw [e]
  split
  next he =>
    rw [he]
    exact phase_diag (S:=live I g a) (fun x => weight I g a x ^ n) fun x hx => by rw [norm_pow,h.unit_weight ha x hx,one_pow]
  next he => exact power_off h.active (weight I g a) ho.pos z he

theorem transfer (h : Sharp I g a θ) (ho : Odd n) (ha : ∀ i, ‖a i‖ = 1)
    (eq : product I g a conj = product Iᶜ g a conj) :
    terms I g (fun i => a i ^ n) * Series.flip (starRingEnd ℂ) (terms I g (fun i => a i ^ n)) =
    terms Iᶜ g (fun i => a i ^ n) * Series.flip (starRingEnd ℂ) (terms Iᶜ g (fun i => a i ^ n)) := by
  apply AddMonoidAlgebra.ext
  ext z
  rw [product_coeff,product_coeff,h.product_power ho ha,h.swap.product_power ho ha,eq,h.sides]

#print axioms transfer
end Sharp
end RegularDissection.EvenAngles.Support
