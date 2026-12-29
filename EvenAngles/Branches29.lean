import EvenAngles.Divides29
import EvenAngles.Actual29
import EvenAngles.Multiplicity29

/- §3 and §4.1. From either of the two boundary equations to the
   bound for the angles of the given isometries. The area equation
   passes through integer coefficients before reduction modulo two. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Pentagon
open scoped ComplexConjugate
namespace Series
open AddMonoidAlgebra

variable {k : ℕ} (I : Finset (Fin k)) (g : Fin k → ℝ)
def counts (K : Type*) [CommRing K] := terms I g (fun _ => (1:K))

theorem total_counts : total (counts I g ℤ) = (I.card : ℤ) := by
  simp [counts,terms,total,liftNCRingHom_single]

theorem embed_counts : embed ℝ (counts I g ℤ) = counts I g ℝ := by
  simp [counts,terms]

theorem area_dvd {F : R ℝ} (h : counts I g ℝ * F + counts Iᶜ g ℝ * rev F = 1) :
    (k : R ℤ) ∣ counts I g ℤ * rev (counts I g ℤ) -
      counts Iᶜ g ℤ * rev (counts Iᶜ g ℤ) := by
  apply divides _ _ F
  · rw [total_counts,total_counts,← Nat.cast_add,card_add_card_compl,Fintype.card_fin]
  rwa [embed_counts,embed_counts]

theorem reduce_counts (p : ℕ) : reduce p (counts I g ℤ) = counts I g (ZMod p) := by
  simp [counts,terms,reduce,mapRingHom_single]

theorem reduce_rev (p : ℕ) (A : R ℤ) : reduce p (rev A) = rev (reduce p A) :=
  embed_rev A

theorem parity_product (he : Even k) {F : R ℝ}
    (h : counts I g ℝ * F + counts Iᶜ g ℝ * rev F = 1) :
    Support.product I g (fun _ => (1:ZMod 2)) id =
      Support.product Iᶜ g (fun _ => (1:ZMod 2)) id := by
  have dvd : (↑(2:ℕ) : R ℤ) ∣ (k : R ℤ) := Nat.cast_dvd_cast (even_iff_two_dvd.mp he)
  have e := (mod_zero 2 _).mpr (dvd_trans dvd (area_dvd I g h))
  rw [map_sub,map_mul,map_mul,reduce_rev,reduce_rev,reduce_counts,reduce_counts] at e
  exact to_product I g _ (σ:=RingHom.id (ZMod 2)) (sub_eq_zero.mp e)
end Series

namespace Placement
open Series
variable {k d : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (p : ∀ i, Placement (f i))
    (L : ℝ →ₗ[ℚ] ℝ)

def factor (j : ℕ) (I : Finset (Fin k)) :=
  terms I (L ∘ arg p) (fun i => ((p i).u:ℂ)^j)

def normal (j : ℕ) (W : R ℂ) :=
  factor p L j (positive p) * W +
  factor p L j (positive p)ᶜ * Series.flip (starRingEnd ℂ) W

def area (F : R ℝ) :=
  counts (positive p) (L ∘ arg p) ℝ * F +
  counts (positive p)ᶜ (L ∘ arg p) ℝ * Series.rev F

theorem normal_product {W : R ℂ} (hw : W ≠ 0) (h : normal p L 1 W = 0) :
    Support.product (positive p) (L ∘ arg p) (fun i => ((p i).u:ℂ)) conj =
    Support.product (positive p)ᶜ (L ∘ arg p) (fun i => ((p i).u:ℂ)) conj := by
  simp only [normal,factor,pow_one] at h
  exact to_product _ _ _ (cancel (σ:=starRingEnd ℂ) (fun z => star_star z) h hw)

theorem from_equations {θ : Fin d → ℝ} (red : Support.reduces L)
    (pos : 0 < k) (he : Even k)
    (hr : ∀ i, relative f (θ i)) (hi : independent θ)
    (eq : (∃ W, W ≠ 0 ∧ normal p L 1 W = 0) ∨ (∃ F, area p L F = 1)) :
    2*(d+1) ≤ k := by
  rcases eq with ⟨W,hw,e⟩ | ⟨F,e⟩
  · exact bound p red _ pos (fun i => Circle.coe_ne_zero _)
      (fun _ h => (map_ne_zero (starRingEnd ℂ)).mpr h) (normal_product p L hw e) hr hi
  exact bound p red _ pos (fun _ => one_ne_zero) (fun _ h => h)
    (parity_product (positive p) (L ∘ arg p) he (F:=F) e) hr hi

#print axioms Series.area_dvd
#print axioms Series.parity_product
#print axioms normal_product
#print axioms from_equations
end Placement
end RegularDissection.EvenAngles
