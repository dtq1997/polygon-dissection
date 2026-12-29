import EvenAngles.Locate29
import EvenAngles.Pairs

/- §4.4. Use both actual translation vectors in each pair. No relation
   between the offsets of different pairs has been assumed. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Pentagon Finset Series
open scoped ComplexConjugate

namespace Placement.Grouping
variable {k n d : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
  {p : ∀ i, Placement (f i)} (r : Grouping p n d) {s : Scale}

theorem two_translations (U : ℂ) (hu : U ≠ 0) (b : Bool) (Z : Plane → ℂ)
    (Y : Bool → Plane → ℂ)
    (h : ∀ ε x, Y ε x - Y ε 0 = oriented b ((if ε then -U else U) * (Z x - Z 0))) :
    ∃ a c : ℂ, ∀ ε x, Y ε x = c + (if ε then -1 else 1) * oriented b (U * (Z x - a)) := by
  let D := (Y false 0 - Y true 0)/2
  refine ⟨Z 0 - oriented b D / U,(Y false 0 + Y true 0)/2,fun ε x => ?_⟩
  have e : U * (Z x - (Z 0 - oriented b D / U)) = U * (Z x - Z 0) + oriented b D := by
    rw [show Z x - (Z 0 - oriented b D / U) = Z x - Z 0 + oriented b D / U by abel,
      mul_add,mul_div_cancel₀ _ hu]
  rw [e]
  have hx := h ε x
  cases ε <;> cases b <;>
    simp only [oriented,Bool.false_eq_true,ite_true,ite_false,map_add,starRingEnd_self_apply,
      neg_mul,map_neg,D] at hx ⊢ <;> linear_combination hx

def direct := univ.filter (fun i : Fin d => (p (r.e (.inr (i,false)))).rev = false)

theorem direct_apply (i : Fin d) (z : ℂ) :
    phase r.direct i z = oriented (p (r.e (.inr (i,false)))).rev z := by
  simp only [phase,direct,mem_filter,mem_univ,true_and,oriented]
  cases (p (r.e (.inr (i,false)))).rev <;> rfl

theorem parametrize (t : Circle) (e : t^2 * (r.base false * r.base true) = 1) (i : Fin d) :
    ∃ a c : ℂ, ∀ b x, axis t (f (r.e (.inr (i,b))) x) = c + (if b then -1 else 1) *
      phase r.direct i ((r.u i:ℂ) * (axis t (f (r.e (.inl false)) x) - a)) := by
  simp_rw [r.direct_apply]
  apply two_translations _ (Circle.coe_ne_zero _) _
    (fun x => axis t (f (r.e (.inl false)) x))
    (fun b x => axis t (f (r.e (.inr (i,b))) x))
  intro b x
  rw [r.aligned t e,r.align_pair]
  cases b
  · rfl
  rw [r.orient,ite_eq_left rfl,Circle.coe_neg]
  rfl

theorem as_pairs (h : Dissects (OddFour.polygon n) P f)
    (hn : 5≤n) (hk : 2≤k) (ho : Odd n) (li : LinearIndependent ℚ (r.turns s)) :
    ∃ q : Pairs n d f, q.axis '' OddFour.polygon n = RegThree.frame n 1 := by
  obtain ⟨t,ht,e⟩ := r.choose_axis ho
  choose a c place using r.parametrize t e
  have frame := axis_frame t ht (show 0<n by omega)
  have invariant : (fun z : ℂ => conj z) '' (axis t '' OddFour.polygon n) =
      axis t '' OddFour.polygon n := by
    rw [frame]
    exact RegThree.flip_frame _
  have hu (i) : (r.u i:ℂ) * conj (r.u i:ℂ) = 1 := by
    rw [← Complex.inv_eq_conj (Circle.norm_coe _),mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  exact ⟨⟨r.e,axis t,axis_zero t,invariant,r.mirror h hn hk ho li t ht e,
    r.direct,fun i => (r.u i:ℂ),a,c,hu,r.free s li,place⟩,frame⟩

end Placement.Grouping

theorem equality_pairs {k n d : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
    {θ : Fin d → ℝ}
    (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (ho : Odd n) (hk : 6≤k)
    (hd : k=2*(d+1)) (hr : ∀ i, relative f (θ i)) (hi : independent θ) :
    ∃ q : Pairs n d f, q.axis '' OddFour.polygon n = RegThree.frame n 1 := by
  obtain ⟨L,red⟩ := Support.projection
  let s : Scale := ⟨L,red⟩
  let p (i : Fin k) := Classical.choice (Placement.exists_of_iso (f i))
  obtain ⟨r⟩ := (Placement.top p s h hn ho hk hd hr hi).grouping ho
  exact r.as_pairs h hn (by omega) ho (r.independent_turns s hr hi)

#print axioms equality_pairs
end RegularDissection.EvenAngles
