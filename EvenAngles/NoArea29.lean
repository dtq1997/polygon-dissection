import EvenAngles.Character29

/- §4.2. A single evaluation kills both sides of a symmetric pair.
   A general version is also used with the nth powers in §4.3. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Series Finset AddMonoidAlgebra
open scoped ComplexConjugate

theorem system.only_one {A B X Y : R ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : system A B (Scale.scalar z) X Y)
    (eq : A * Series.flip (starRingEnd ℂ) A = B * Series.flip (starRingEnd ℂ) B)
    {S : Finset ℝ} {a : ℝ → ℂ} (hs : Support.separates S)
    (terms : A = ∑ x ∈ S, single x (a x)) (unit : ∀ x ∈ S, ‖a x‖ = 1) :
    S.card = 1 ∧ B = Series.flip (starRingEnd ℂ) A := by
  have ne : Scale.scalar z ≠ 0 := by
    intro e
    have h' := congrArg (evaluate 0) e
    rw [evaluate_scalar,map_zero] at h'
    exact hz h'
  have rev := h.normalized ne eq
  have ok (L : ℝ →+ ℝ) : evaluate L A ≠ 0 := by
    intro zero
    have e := congrArg (evaluate L) h.1
    rw [rev,map_add,map_mul,map_mul,evaluate_flip,zero,map_zero,zero_mul,zero_mul,
      add_zero,evaluate_scalar] at e
    exact hz e.symm
  refine ⟨?_,rev⟩
  by_cases empty : S = ∅
  · rw [empty,sum_empty] at terms
    exact (ok 0 (by rw [terms,map_zero])).elim
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
  by_contra wrong
  obtain ⟨L,hL⟩ := vanish hs (by omega) a unit
  exact ok L (terms.symm ▸ hL)

namespace Support.Sharp
open Series
variable {d k : ℕ} {I : Finset (Fin k)} {g : Fin k → ℝ} {θ : Fin d → ℝ}
    {K : Type*} [CommRing K] [DecidableEq K] {a : Fin k → K}

theorem counts_sum (h : Sharp I g a θ) (hd : 0<d)
    (same : directions (I.image g) = directions (Iᶜ.image g)) :
    counts I g ℂ = ∑ x ∈ I.image g, single x (1:ℂ) := by
  have he := collect I g (fun _ => (1:ℤ))
  rw [mult_live] at he
  have e := congrArg (embed ℂ) he
  rw [map_sum] at e
  have eq : embed ℂ (terms I g (fun _ => (1:ℤ))) = counts I g ℂ := by simp [counts,terms]
  rw [← eq,e]
  apply sum_congr rfl
  intro x hx
  rw [embed_term,show weight I g (fun _ => (1:ℤ)) x = 1 from (h.all_single hd same).2 x hx,
    Int.cast_one]

theorem impossible_area (h : Sharp I g a θ) (hk : 6≤k)
    {X Y : R ℂ} {z : ℂ} (hz : z ≠ 0)
    (e : system (counts I g ℂ) (counts Iᶜ g ℂ) (Scale.scalar z) X Y) : False := by
  have hd : 0<d := by have := h.bound; omega
  obtain ⟨F,hF⟩ := average z I g hz e
  have dv := area_dvd I g hF
  have same := h.full_same hk dv
  have eq := congrArg (embed ℂ) (h.count_eq hk hd dv)
  have eq' : counts I g ℂ * Series.flip (starRingEnd ℂ) (counts I g ℂ) =
      counts Iᶜ g ℂ * Series.flip (starRingEnd ℂ) (counts Iᶜ g ℂ) := by
    simpa only [map_mul,counts,terms,map_sum,embed_term,Series.rev,flip_term,
      RingHom.id_apply,map_one,Int.cast_one] using eq
  have one := (e.only_one hz eq' h.full (a:=fun _ => 1) (h.counts_sum hd same)
    (fun _ _ => norm_one)).1
  have card := (h.all_single hd same).1
  omega

#print axioms impossible_area
end Support.Sharp

namespace Placement
open Pentagon
variable {d k n : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
  {θ : Fin d → ℝ} (p : ∀ i, Placement (f i)) (s : Scale)

theorem sharp_data {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (hd : k=2*(d+1)) (hr : ∀ i, relative f (θ i)) (hi : independent θ)
    {a : Fin k → K} (ha : ∀ i, a i ≠ 0)
    {σ : K → K} (hs : ∀ x, x ≠ 0 → σ x ≠ 0)
    (eq : Support.product (positive p) (s.L ∘ arg p) a σ =
          Support.product (positive p)ᶜ (s.L ∘ arg p) a σ) :
    Support.Sharp (positive p) (s.L ∘ arg p) a (s.L ∘ θ) := by
  apply Support.sharp hd ha hs eq (Support.lift_angles s.red hi)
  intro i
  obtain ⟨j,l,hj,h⟩ := difference p (hr i)
  have e := (s.red _).mpr h
  rw [map_sub,map_sub] at e
  exact ⟨j,l,hj,sub_eq_zero.mp e⟩

include p in
theorem nonzero_first (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 6≤k)
    (hd : k=2*(d+1)) (hr : ∀ i, relative f (θ i)) (hi : independent θ) :
    s.W n 1 (RegThree.coords '' P) false ≠ 0 ∨ s.W n 1 (RegThree.coords '' P) true ≠ 0 := by
  by_contra! zero
  have hz : ∀ c, s.W n 1 (RegThree.coords '' P) c = 0 := by
    rintro (_|_)
    · exact zero.1
    exact zero.2
  obtain ⟨z,hz',X,Y,e⟩ := actual_second p s h hn (by omega) hz
  obtain ⟨F,hF⟩ := average z _ _ hz' e
  have eq := parity_product (positive p) (s.L ∘ arg p) ⟨d+1,by omega⟩ hF
  have data := sharp_data p s hd hr hi (fun _ => one_ne_zero) (fun _ ne => ne) eq
  exact data.impossible_area hk hz' e

#print axioms nonzero_first
end Placement
end RegularDissection.EvenAngles
