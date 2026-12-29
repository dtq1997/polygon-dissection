import EvenAngles.PairedModel29
import EvenAngles.Profile29

/- §5.1. At a single direction, the centre of each opposite pair
   cancels, and the offset in the original piece survives. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset
open Series.Scale (follow_eq sense unit)
variable {Q : Set ℂ}

def side (c : Bool) := if c then q.Iᶜ else q.I

def term (j : ℕ) (Q : Set ℂ) (c : Bool) (y : Circle) (l : Label d) :=
  (RegThree.Boundary.value n j 2 Q (follow (q.b l) (q.mult l) (c,y)) +
    2*vect (c,y) (q.tr l)*RegThree.Boundary.value n j 1 Q (follow (q.b l) (q.mult l) (c,y))) /
     (2*rayDir n j)

def G (n j : ℕ) (Q : Set ℂ) (a : ℂ) (c : Bool) (y : Circle) :=
  E n j Q c y - (if c then conj a else a) * W n j Q c y

theorem finite_G (hp : Region Q) (hn : 5≤n) (j : ℕ) (a : ℂ) (c : Bool) :
    Function.HasFiniteSupport (G n j Q a c) :=
  (finite_E hp hn j c).fun_sub ((finite_W hp hn j c).fun_mul_right _)

theorem term_single (j : ℕ) (Q : Set ℂ) (c : Bool) (y : Circle) :
    q.term j Q c y (.inl true) + q.term j Q c y (.inl false) =
      E n j Q false y + E n j Q true y := by
  cases c <;> simp [term,b,tr,mult,vect,follow_eq,Series.Scale.unit,sense,E,add_comm]

theorem term_pair (hp : Region Q) (hn : 5 ≤ n) (j : ℕ) (c : Bool) (y : Circle) (i : Fin d) :
    q.term j Q c y (.inr (i,true)) + q.term j Q c y (.inr (i,false)) =
      if i ∈ q.side c then 2 * G n j Q (q.a i) false (y*q.rot i)
      else 2 * G n j Q (q.a i) true (y*(q.rot i)⁻¹) := by
  have e : (q.u i)⁻¹ = conj (q.u i) := Complex.inv_eq_conj (Circle.norm_coe (q.rot i))
  cases c <;> by_cases hi : i ∈ q.I <;>
    simp [term,b,tr,mult,rev,spin,vect,follow_eq,Series.Scale.unit,sense,phase,side,hi,G,E,W,
      value_neg hp hn,e] <;> ring

theorem pair_first (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (j : ℕ) (y : Circle) :
    W n j Q false y + W n j Q true y = (y:ℂ) * (outer n j 1 y / rayDir n j) := by
  have h := Boundary.first L hn j (false,y)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,b,mult,follow_eq,Series.Scale.unit,sense,Bool.false_eq_true,ite_false,ite_true,
    mul_one,mul_neg,value_neg L.shape hn,pow_one,neg_one_mul,neg_add_cancel,sum_const_zero,
    add_zero] at h
  rw [W,W,← mul_add,← add_div,add_comm,h]

theorem pair_second (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (j : ℕ) (c : Bool) (y : Circle) :
    E n j Q false y + E n j Q true y +
      ((∑ i ∈ q.side c, 2 * G n j Q (q.a i) false (y*q.rot i)) +
       (∑ i ∈ (q.side c)ᶜ, 2 * G n j Q (q.a i) true (y*(q.rot i)⁻¹))) =
      outer n j 2 y / (2*rayDir n j) := by
  have h : (∑ l, q.term j Q c y l) = outer n j 2 y / (2*rayDir n j) := by
    unfold term
    rw [← Finset.sum_div,second L hn]
  rw [← h,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,q.term_single,q.term_pair L.shape hn]
  congr 1
  rw [← sum_add_sum_compl (q.side c) (fun i => if i ∈ q.side c then
      2 * G n j Q (q.a i) false (y*q.rot i) else 2 * G n j Q (q.a i) true (y*(q.rot i)⁻¹))]
  exact congrArg₂ (·+·) (sum_congr rfl fun i hi => (ite_eq_left hi).symm)
    (sum_congr rfl fun i hi => (ite_eq_right (mem_compl.mp hi)).symm)

#print axioms pair_first
#print axioms pair_second
end RegularDissection.EvenAngles.Pairs
