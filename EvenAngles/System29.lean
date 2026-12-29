import EvenAngles.Weighted29
import EvenAngles.Outer29

/- Collect the actual placements in each orientation. Rows from the
   reflected dissection reverse the multipliers, and swap the columns.
   No relation between the two columns of a single edge is assumed. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset RegThree RegThree.Boundary Series Series.Scale
open scoped ComplexConjugate

def system (A B U X Y : R ℂ) : Prop :=
  A * X + B * Y = U ∧
  Series.flip (starRingEnd ℂ) A * Y + Series.flip (starRingEnd ℂ) B * X = U

namespace Placement
variable {k n : ℕ} {f : Fin k → Plane ≃ᵢ Plane} {P : Set Plane}
  (p : ∀ i, Placement (f i)) (s : Scale)

theorem gather (m : ℕ) (H : Bool → R ℂ) (U : R ℂ)
    (e : ∀ c, (∑ i, s.wave m (Scale.unit c (p i).u) * H (Scale.sense c (p i).rev)) = U) :
    system (factor p s.L m (positive p)) (factor p s.L m (positive p)ᶜ) U
      (H false) (H true) := by
  have ep (i) (hi : i ∈ positive p) : (p i).rev = false := (mem_filter.mp hi).2
  have en (i) (hi : i ∈ (positive p)ᶜ) : (p i).rev = true := by
    simpa [positive] using hi
  have fac (I) : factor p s.L m I = ∑ i ∈ I, s.wave m (p i).u := rfl
  constructor
  · rw [← e false,← sum_add_sum_compl (positive p),fac,fac,sum_mul,sum_mul]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => by rw [ep i hi]; rfl)
      (sum_congr rfl fun i hi => by rw [en i hi]; rfl)
  rw [← e true,← sum_add_sum_compl (positive p),fac,fac,map_sum,map_sum,sum_mul,sum_mul]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [ep i hi,← wave_inv]; rfl)
    (sum_congr rfl fun i hi => by rw [en i hi,← wave_inv]; rfl)

theorem actual_first (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 0<k)
    (m : ℕ) :
    system (factor p s.L m (positive p)) (factor p s.L m (positive p)ᶜ)
      (s.T m (outer n 0 1)) (s.W n m (coords '' P) false) (s.W n m (coords '' P) true) := by
  obtain ⟨L⟩ := model p h (by omega) hk
  exact gather p s m (s.W n m (coords '' P)) _ (s.weighted_first L hn m)

theorem actual_zero (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 0<k) :
    system (factor p s.L 1 (positive p)) (factor p s.L 1 (positive p)ᶜ)
      0 (s.W n 1 (coords '' P) false) (s.W n 1 (coords '' P) true) := by
  rw [← s.outer_first hn]
  exact actual_first p s h hn hk 1

theorem actual_nth (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (ho : Odd n)
    (hk : 0<k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ X Y, system (factor p s.L n (positive p))
      (factor p s.L n (positive p)ᶜ) (scalar z) X Y := by
  have e := actual_first p s h hn hk n
  rw [s.outer_nth hn ho] at e
  exact ⟨_,by simpa using Scale.nonzero hn (by decide : 0<1) (by omega),_,_,e⟩

theorem actual_second (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 0<k)
    (hz : ∀ c, s.W n 1 (coords '' P) c = 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ X Y, system (counts (positive p) (s.L ∘ arg p) ℂ)
      (counts (positive p)ᶜ (s.L ∘ arg p) ℂ) (scalar z) X Y := by
  obtain ⟨L⟩ := model p h (by omega) hk
  have e := gather p s 0 (s.E n (coords '' P)) _ (s.weighted_second L hn hz)
  have fac (I) : factor p s.L 0 I = counts I (s.L ∘ arg p) ℂ := by
    simp only [factor,counts,pow_zero]
  rw [s.outer_second hn,fac,fac] at e
  exact ⟨_,Scale.nonzero hn (by decide : 0<2) (by omega),_,_,e⟩

#print axioms actual_zero
#print axioms actual_nth
#print axioms actual_second
end Placement
end RegularDissection.EvenAngles
