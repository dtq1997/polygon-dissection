import EvenAngles.Rows29
import EvenAngles.Parallel29

/- Parity adapted from Libra, Hepta/BoundaryMoments.lean (Apache-2.0).
   Changes: both orientation classes, any edge, both powers. The first
   moment divided by the directed side is real by the weighted balance.
   See LICENSE-Libra and NOTICE-Libra. -/
noncomputable section
namespace RegThree.Boundary
open Function Complex
open scoped ComplexConjugate
variable {n : ℕ} {Q : Set ℂ}

theorem value_neg (hp : Region Q) (hn : 5 ≤ n) (j m : ℕ) (c : Bool) (y : Circle) :
    value n j m Q (c,-y) = (-1 : ℂ)^m * value n j m Q (c,y) := by
  let d := rayDir n j
  have hd : d ≠ 0 := rayDir_ne hn _
  have ht (z : ℂ) : (ends n j Q (c,-y)).coeff (-z) = (ends n j Q (c,y)).coeff z := by
    rw [ends,ends,(hp.viewed _).coeff hd,(hp.viewed _).coeff hd,view,view,tip_turn,tip_turn,
        Circle.coe_neg,neg_div_neg_eq,div_neg,tip,tip,neg_neg,add_comm]
  change (∑ᶠ z, ((ends n j Q (c,-y)).coeff z : ℂ) * z ^ m) =
    _ * (∑ᶠ z, ((ends n j Q (c,y)).coeff z : ℂ) * z ^ m)
  rw [← finsum_comp_equiv (Equiv.neg ℂ),mul_finsum]
  apply finsum_congr
  intro z
  rw [Equiv.neg_apply,ht,neg_pow]
  ring

theorem value_real (hp : Region Q) (hn : 5 ≤ n) (j : ℕ) (c : Bool) (y : Circle) :
    conj (value n j 1 Q (c,y) / rayDir n j) = value n j 1 Q (c,y) / rayDir n j := by
  have hd := rayDir_ne hn j
  have hr := hp.viewed (c,y)
  let t := fun z => tip (view (c,y) Q) z (rayDir n j)
  have hf : HasFiniteSupport t := hr.finite_tip hd
  have hs : HasFiniteSupport (fun z => (t z:ℂ)*(z / rayDir n j)) :=
    (hf.comp (g:=fun a : ℤ => (a:ℂ)) (by simp)).fun_mul_left _
  rw [Complex.conj_eq_iff_im]
  change ((∑ᶠ z, ((tips (view (c,y) Q) (rayDir n j)).coeff z : ℂ) * z ^ 1) / _).im = 0
  simp only [hr.coeff hd,pow_one,div_eq_mul_inv,finsum_mul,mul_assoc]
  change Complex.imAddGroupHom (∑ᶠ z, (t z:ℂ)*(z / rayDir n j)) = 0
  rw [map_finsum _ hs]
  simpa [t,height,mul_im] using Parallel.weighted hr hd

def W (n j : ℕ) (Q : Set ℂ) (c : Bool) (y : Circle) :=
  (y:ℂ) * (value n j 1 Q (c,y) / rayDir n j)

def E (n j : ℕ) (Q : Set ℂ) (c : Bool) (y : Circle) :=
  value n j 2 Q (c,y) / (2 * rayDir n j)

theorem finite_col (hp : Region Q) (hn : 5≤n) (j m : ℕ) (c : Bool) :
    HasFiniteSupport (fun y => value n j m Q (c,y)) :=
  HasFiniteSupport.comp_of_injective (g:=fun y => (c,y)) (fun _ _ e => congrArg Prod.snd e)
    (finite_value hp hn j m)

theorem finite_W (hp : Region Q) (hn : 5≤n) (j : ℕ) (c : Bool) :
    HasFiniteSupport (W n j Q c) :=
  ((finite_col hp hn j 1 c).comp (g:=fun z => z / rayDir n j) (zero_div _)).fun_mul_right _

theorem finite_E (hp : Region Q) (hn : 5≤n) (j : ℕ) (c : Bool) :
    HasFiniteSupport (E n j Q c) :=
  (finite_col hp hn j 2 c).comp (g:=fun z => z / (2*rayDir n j)) (zero_div _)

#print axioms value_neg
#print axioms value_real
end RegThree.Boundary
