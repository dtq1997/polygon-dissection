/- Adapted from Libra, Hepta/BoundaryMoments.lean, Apache-2.0.
   https://github.com/yingqi-z20/congruent-polygon-dissections/blob/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/heptagon5/formal/Hepta/BoundaryMoments.lean
   Changes: keep translation identities only, restore two private RegThree.Moments proofs, no fixed n or k.
   See LICENSE-Libra and NOTICE-Libra in this directory. -/
import EvenAngles.TipTotal29

noncomputable section
namespace RegThree.Boundary
open Set Function Complex AddMonoidAlgebra
open scoped ComplexConjugate

variable {u v w : ℂ → ℤ}

private theorem on_support (hw : HasFiniteSupport w) (f : ℂ → ℂ) :
    (∑ᶠ z, (w z : ℂ) * f z) = ∑ z ∈ hw.toFinset, (w z : ℂ) * f z := by
  apply finsum_eq_sum_of_support_subset
  intro z hz
  exact hw.mem_toFinset.mpr (show w z ≠ 0 from fun h => hz (by simp [h]))

private theorem moment_add (hu : HasFiniteSupport u) (hv : HasFiniteSupport v) (k : ℕ) :
    moment k (u + v) = moment k u + moment k v := by
  have hf {g : ℂ → ℤ} (hg : HasFiniteSupport g) : HasFiniteSupport (fun z => (g z : ℂ) * z^k) :=
    (hg.comp (g := fun a : ℤ => (a : ℂ)) (by simp)).mul_left (fun z => z^k)
  simp only [moment,Pi.add_apply,Int.cast_add,add_mul,finsum_add_distrib (hf hu) (hf hv)]

def M (k : ℕ) : Mass →+ ℂ where
  toFun P := moment k P.coeff
  map_zero' := by simp
  map_add' P Q := by
    rw [coeff_add]
    exact moment_add P.coeff.hasFiniteSupport Q.coeff.hasFiniteSupport k

theorem M_X (k : ℕ) (x : ℂ) : M k (X x) = x ^ k := by
  change (∑ᶠ z, ((X x).coeff z : ℂ) * z ^ k) = _
  rw [finsum_eq_single _ x (fun _ h => by simp [X,h])]
  simp [X]

theorem M_tips_zero {Q : Set ℂ} {d : ℂ} (hQ : Region Q) (hd : d ≠ 0) :
    M 0 (tips Q d) = 0 := by
  change (∑ᶠ z, ((tips Q d).coeff z : ℂ) * z ^ 0) = _
  simp only [hQ.coeff hd,pow_zero,mul_one]
  simpa [hQ.tip_total hd] using (map_finsum (Int.castRingHom ℂ) (hQ.finite_tip hd)).symm

theorem M_move (P : Mass) (k : ℕ) (t : ℂ) :
    M k (X t * P) = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset, (P.coeff z : ℂ) * (z+t)^k := by
  change (∑ᶠ z, ((X t * P).coeff z : ℂ) * z ^ k) = _
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,shift_coeff,add_sub_cancel_right]
  exact on_support P.coeff.hasFiniteSupport (fun z => (z+t)^k)

theorem M_one_move {P : Mass} (hP : M 0 P = 0) (t : ℂ) : M 1 (X t * P) = M 1 P := by
  have h : M 1 (X t * P) = M 1 P + t * M 0 P := by
    rw [M_move,show M 1 P = M 1 (X 0 * P) by simp,show M 0 P = M 0 (X 0 * P) by simp,
      M_move,M_move,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h,hP,mul_zero,add_zero]

theorem M_two_move {P : Mass} (hP : M 0 P = 0) (t : ℂ) :
    M 2 (X t * P) = M 2 P + 2 * t * M 1 P := by
  have h : M 2 (X t * P) = M 2 P + 2 * t * M 1 P + t^2 * M 0 P := by
    have hz (k : ℕ) : M k P = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset,
        (P.coeff z : ℂ) * (z+0)^k := by simpa using M_move P k 0
    rw [M_move,hz,hz,hz,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h,hP,mul_zero,add_zero]

#print axioms Region.tip_total
#print axioms M_one_move
#print axioms M_two_move
end RegThree.Boundary
