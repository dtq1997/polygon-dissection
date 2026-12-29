import EvenAngles.Centred29

/- §5.2. Keep the selected directions unchanged while conjugating the
   coordinate. The coefficient of the length is real before the factor
   y, so only the square of each multiplier enters the substitution. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}
variable {Q : Set ℂ} {a : ℂ}

def dual (z : Fin d → ℂ) (i : Fin d) := conj (z i / q.u i ^ 2)

theorem nz (i : Fin d) : q.u i ≠ 0 := left_ne_zero_of_mul_eq_one (q.unit i)

theorem dual_nz (hz : ∀ i, z i ≠ 0) (i : Fin d) : q.dual z i ≠ 0 :=
  (map_ne_zero _).mpr (div_ne_zero (hz i) (pow_ne_zero _ (q.nz i)))

theorem mon_dual (z : Fin d → ℂ) (v : Fin d → ℤ) :
    conj (mon (q.dual z) v) = mon z v / (q.U v : ℂ)^2 := by
  rw [q.U_val]
  simp only [mon,map_prod,dual,map_zpow₀,starRingEnd_self_apply,sq,div_zpow,mul_zpow,
    prod_div_distrib,prod_mul_distrib]

theorem dual_W (hp : Region Q) (hn : 5≤n) (j : ℕ) (z : Fin d → ℂ) (c : Bool) :
    conj (q.eval (q.dual z) (W n j Q c)) = q.eval z (W n j Q c) := by
  rw [eval,eval,map_finsum _ (q.finite_eval _ (finite_W hp hn j c))]
  apply finsum_congr
  intro v
  rw [map_mul,q.mon_dual,W,map_mul,value_real hp hn,← Complex.inv_eq_conj (Circle.norm_coe _),
      Circle.coe_inv,inv_inv]
  have hu := Circle.coe_ne_zero (q.U v)
  field_simp

theorem dual_row (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (ha : ∀ i, q.a i = a) (j : ℕ) (hz : ∀ i, z i ≠ 0) (c : Bool) :
    (1 + 2 * ∑ i ∈ q.side c, z i / q.u i ^ 2) *
        conj (q.eval (q.dual z) (G n j Q a false)) +
    (1 + 2 * ∑ i ∈ (q.side c)ᶜ, (z i / q.u i ^ 2)⁻¹) *
        conj (q.eval (q.dual z) (G n j Q a true)) =
    conj (mid n j) - conj a*q.eval z (W n j Q false) - a*q.eval z (W n j Q true) := by
  have h := congrArg (starRingEnd ℂ) (q.row L hn ho ha j (q.dual_nz hz) c)
  have h₁ (i) : conj (q.dual z i) = z i / q.u i ^ 2 := by simp [dual]
  simpa only [map_add,map_mul,map_sub,map_one,map_ofNat,map_sum,map_inv₀,h₁,
    q.dual_W L.shape hn,starRingEnd_self_apply] using h

theorem actual_edge (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (ha : ∀ i, q.a i = a) (j : ℕ) : RegularDissection.EvenAngles.edge q.I
      (fun i => q.u i ^ 2) a (mid n j) := by
  intro z hz
  refine ⟨_,_,q.lengths L hn ho j z,⟨_,_,q.row L hn ho ha j hz false,?_⟩,
    ⟨_,_,q.dual_row L hn ho ha j hz false,?_⟩⟩
  · simpa [side] using q.row L hn ho ha j hz true
  · simpa [side] using q.dual_row L hn ho ha j hz true

#print axioms actual_edge
end RegularDissection.EvenAngles.Pairs
