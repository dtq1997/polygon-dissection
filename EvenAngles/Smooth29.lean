import EvenAngles.Dual29
import EvenAngles.Six

/- §6.1. All terms can be summed on a fixed finite set of indices,
   even while the nonzero evaluation parameters vary. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}
variable {Q : Set ℂ} {a : ℂ}

theorem eval_continuous (hg : HasFiniteSupport g) {z : ℂ → Fin d → ℂ}
    (hc : ∀ i, ContinuousAt (fun t => z t i) 1) (hz : ∀ i, z 1 i ≠ 0) :
    ContinuousAt (fun t => q.eval (z t) g) 1 := by
  have hs := q.finite_index hg
  have h (t : ℂ) : q.eval (z t) g = ∑ v ∈ hs.toFinset, mon (z t) v * g (q.U v)⁻¹ := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    exact hs.mem_toFinset.mpr (show g (q.U v)⁻¹ ≠ 0 from fun e => hv (by simp [e]))
  simp_rw [h]
  have hm (v : Fin d → ℤ) : ContinuousAt (fun t => mon (z t) v) 1 := by
    have hi (i) : ContinuousAt (fun t => z t i ^ v i) 1 := (hc i).zpow₀ _ (.inl (hz i))
    have all (I : Finset (Fin d)) : ContinuousAt (fun t => ∏ i ∈ I, z t i ^ v i) 1 := by
      induction I using Finset.induction_on with
      | empty => simp; exact continuousAt_const
      | @insert i I hi' ih =>
        simp only [prod_insert hi']
        exact (hi i).mul ih
    exact all univ
  generalize hs.toFinset = S
  induction S using Finset.induction_on with
  | empty => simp; exact continuousAt_const
  | @insert v S hv ih =>
    simp only [sum_insert hv]
    exact ((hm v).mul continuousAt_const).add ih

theorem dual_continuous (hg : HasFiniteSupport g) {z : ℂ → Fin d → ℂ}
    (hc : ∀ i, ContinuousAt (fun t => z t i) 1) (hz : ∀ i, z 1 i ≠ 0) :
    ContinuousAt (fun t => conj (q.eval (q.dual (z t)) g)) 1 := by
  apply Complex.continuous_conj.continuousAt.comp
  apply q.eval_continuous hg _ (q.dual_nz hz)
  intro i
  exact Complex.continuous_conj.continuousAt.comp ((hc i).div_const _)

theorem sq_ne (i : Fin d) : (q.u i ^ 2)⁻¹ ≠ 1 := by
  intro h
  have e := q.free (Pi.single i 1) 2 (by decide)
  have hu : mon q.u (Pi.single i 1) = q.u i := by
    simpa using mon_step q.nz 0 i 1
  have : Pi.single i (1:ℤ) = (0 : Fin d → ℤ) := e (by
    change mon q.u _ ^ 2 = 1
    rw [hu,inv_eq_one.mp h])
  simpa using congrFun this i

#print axioms dual_continuous
end RegularDissection.EvenAngles.Pairs
