import EvenAngles.Area29

/- §4.1. No parity assumption is needed for the preliminary bound.
   The integer k has some prime divisor when k ≥ 2. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Pentagon Series
open scoped ComplexConjugate

variable {k d n : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane} {θ : Fin d → ℝ}

theorem Series.mod_product (I : Finset (Fin k)) (g : Fin k → ℝ) (q : ℕ) (hq : q ∣ k)
    {F : R ℝ} (h : counts I g ℝ * F + counts Iᶜ g ℝ * Series.rev F = 1) :
    Support.product I g (fun _ => (1:ZMod q)) id =
      Support.product Iᶜ g (fun _ => (1:ZMod q)) id := by
  have dvd : (q : R ℤ) ∣ (k : R ℤ) := Nat.cast_dvd_cast hq
  have e := (mod_zero q _).mpr (dvd_trans dvd (area_dvd I g h))
  rw [map_sub,map_mul,map_mul,reduce_rev,reduce_rev,reduce_counts,reduce_counts] at e
  exact to_product I g _ (σ:=RingHom.id (ZMod q)) (sub_eq_zero.mp e)

namespace Placement
variable (p : ∀ i, Placement (f i)) (s : Scale)

theorem branches (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 0<k) :
    (Support.product (positive p) (s.L ∘ arg p) (fun i => ((p i).u:ℂ)) conj =
      Support.product (positive p)ᶜ (s.L ∘ arg p) (fun i => ((p i).u:ℂ)) conj) ∨
    ∃ F, area p s.L F = 1 := by
  by_cases hz : ∀ c, s.W n 1 (RegThree.coords '' P) c = 0
  · obtain ⟨z,hz',X,Y,e⟩ := actual_second p s h hn hk hz
    exact Or.inr (average z _ _ hz' e)
  left
  have ne : s.W n 1 (RegThree.coords '' P) false ≠ 0 ∨
      s.W n 1 (RegThree.coords '' P) true ≠ 0 := by
    by_contra! h0
    exact hz (by rintro (_|_); exact h0.1; exact h0.2)
  have e := (actual_zero p s h hn hk).homogeneous ne
  simp only [factor,pow_one] at e
  exact to_product _ _ _ e

end Placement

theorem first_bound (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 2≤k)
    (hr : ∀ i, relative f (θ i)) (hi : independent θ) : 2*(d+1) ≤ k := by
  obtain ⟨L,red⟩ := Support.projection
  let s : Scale := ⟨L,red⟩
  let p (i : Fin k) := Classical.choice (Placement.exists_of_iso (f i))
  rcases Placement.branches p s h hn (by omega) with e|⟨F,e⟩
  · exact Placement.bound p s.red _ (by omega) (fun i => Circle.coe_ne_zero _)
      (fun _ H => (map_ne_zero (starRingEnd ℂ)).mpr H) e hr hi
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have : Fact q.Prime := ⟨hq⟩
  exact Placement.bound p s.red _ (by omega) (fun _ => one_ne_zero) (fun _ H => H)
    (Series.mod_product (Placement.positive p) (s.L ∘ Placement.arg p) q hdiv (F:=F) e) hr hi

#print axioms Placement.branches
#print axioms first_bound
end RegularDissection.EvenAngles
