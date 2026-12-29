import EvenAngles.Smooth29
import EvenAngles.Large29

/- §6.1. The two half-turn pairs have the same orientation. Select
   the view in which both are direct, and vary only the first variable. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open Finset RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n 2 f)
  {Q : Set ℂ} {a : ℂ} {c : Bool}

theorem side_not (c : Bool) : q.side (!c) = (q.side c)ᶜ := by
  cases c <;> simp [side]

theorem actual_same (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (ha : ∀ i, q.a i = a) (hc : q.side c = univ) (j : ℕ) :
    same_edge (q.u 0 ^ 2)⁻¹ (q.u 1 ^ 2)⁻¹ a (mid n j) := by
  intro x y hx hy
  let z := fun t : ℂ => ![t*x,y]
  have hz (t : ℂ) (ht : t ≠ 0) (i : Fin 2) : z t i ≠ 0 := by
    fin_cases i
    · exact mul_ne_zero ht hx
    · exact hy
  have hcont (i : Fin 2) : ContinuousAt (fun t => z t i) 1 := by
    fin_cases i <;> simp [z] <;> fun_prop
  let H := fun b => G n j Q a b
  have hfin (b) : Function.HasFiniteSupport (H b) := finite_G L.shape hn j a b
  have p (b) := q.eval_continuous (hfin b) hcont (hz 1 one_ne_zero)
  have p' (b) := q.dual_continuous (hfin b) hcont (hz 1 one_ne_zero)
  refine ⟨fun t => q.eval (z t) (W n j Q false),fun t => q.eval (z t) (W n j Q true),
    q.lengths L hn ho j (z 1),⟨_,_,p false,p true,?_⟩,⟨_,_,p' false,p' true,?_⟩⟩
  · intro t ht
    have h := q.row L hn ho ha j (hz t ht)
    constructor
    · simpa [hc,Fin.sum_univ_two,z,H] using h c
    · simpa [q.side_not,hc,Fin.sum_univ_two,z,H] using h (!c)
  · intro t ht
    have h := q.dual_row L hn ho ha j (hz t ht)
    have u : t*x / q.u 0^2 = t * ((q.u 0^2)⁻¹*x) := by ring
    have v : y / q.u 1^2 = (q.u 1^2)⁻¹*y := by ring
    constructor
    · simpa [hc,Fin.sum_univ_two,z,H,u,v] using h c
    · have hv := h (!c)
      have u' : z t 0 / q.u 0^2 = t * ((q.u 0^2)⁻¹*x) := u
      have v' : z t 1 / q.u 1^2 = (q.u 1^2)⁻¹*y := v
      rw [q.side_not,hc,compl_univ,compl_empty,sum_empty,mul_zero,add_zero,one_mul,
        Fin.sum_univ_two,u',v'] at hv
      exact hv

theorem same_impossible (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n)
    (ha : ∀ i, q.a i = a) (hc : q.side c = univ) : False :=
  same_moments.impossible ⟨_,_,_,_,_,inv_ne_zero (pow_ne_zero _ (q.nz 0)),
    inv_ne_zero (pow_ne_zero _ (q.nz 1)),q.sq_ne 0,q.sq_ne 1,mid_distinct hn,
    q.actual_same L hn ho ha hc 0,q.actual_same L hn ho ha hc 1⟩

#print axioms same_impossible
end RegularDissection.EvenAngles.Pairs
