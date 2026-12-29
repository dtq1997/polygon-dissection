import EvenAngles.Dual29

/- The sides starting at the first two vertices have midpoints with
   different projections to the reflection axis. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}
variable {Q : Set ℂ} {a : ℂ}

theorem mid_distinct (hn : 5≤n) :
    mid n 0 + conj (mid n 0) ≠ mid n 1 + conj (mid n 1) := by
  have hn' : 0<n := by omega
  have h₂ : root n ^ 2 ≠ 1 :=
    (root_primitive hn').pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have hu : ‖root n‖ = 1 := cis_norm _
  have hz := (root_primitive hn').ne_zero hn'.ne'
  intro e
  simp only [mid,Nat.reduceAdd,pow_zero,pow_one,map_div₀,map_add,map_pow,map_one,map_ofNat,
    ← Complex.inv_eq_conj hu] at e
  apply h₂
  apply sub_eq_zero.mp
  by_contra bad
  apply pow_ne_zero 2 bad
  field_simp at e
  linear_combination -e

theorem large (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (hd : 3≤d) : False := by
  obtain ⟨a,ha⟩ := q.centred (by omega) (q.balance_of_model L hn ho)
  exact q.inconsistent hd (mid_distinct hn)
    (q.actual_edge L hn ho ha 0) (q.actual_edge L hn ho ha 1)

theorem large_bound {θ : Fin d → ℝ}
    (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (ho : Odd n)
    (hk : 8≤k) (he : Even k) (hr : ∀ i, relative f (θ i)) (hi : independent θ) :
    d ≤ k/2 - 2 := by
  have bnd := first_bound h hn (by omega) hr hi
  by_contra! bad
  obtain ⟨l,hl⟩ := he
  have hd : k=2*(d+1) := by omega
  obtain ⟨r,frame_eq⟩ := equality_pairs h hn ho (by omega) hd hr hi
  obtain ⟨L⟩ := r.paired_model h frame_eq
  exact r.large L hn ho (by omega)

#print axioms large_bound
end RegularDissection.EvenAngles.Pairs
