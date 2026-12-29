import EvenAngles.Degrees29

/- §4.1. Attaining the count controls every individual fibre.
   Nothing is assumed about how the two orientation classes overlap. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset
variable {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
  {I : Finset (Fin k)} {g : Fin k → ℝ} {a : Fin k → K}

theorem exact_cost (ha : ∀ i, a i ≠ 0)
    (sat : (live I g a).card + 2*(dead I g a).card = I.card)
    (x : ℝ) (hx : x ∈ I.image g) :
    (I.filter fun i => g i = x).card = if weight I g a x = 0 then 2 else 1 := by
  let N (t : ℝ) := (I.filter fun i => g i = t).card
  let M (t : ℝ) : ℕ := if weight I g a t = 0 then 2 else 1
  have le (t) (ht : t ∈ I.image g) : M t ≤ N t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hp : 0 < N (g i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    unfold M
    split
    next hz =>
      by_contra! bad
      obtain ⟨j,hj⟩ := card_eq_one.mp (show N (g i) = 1 by omega)
      exact ha j (by simpa only [weight,hj,sum_singleton] using hz)
    next => exact hp
  have sum : (∑ t ∈ I.image g, M t) = ∑ t ∈ I.image g, N t := by
    have a1 : (∑ t ∈ live I g a, M t) = (live I g a).card := by
      have e := sum_congr (s₁:=live I g a) (s₂:=live I g a) (f:=M) (g:=fun _ => (1:ℕ))
        rfl (fun t ht => ite_eq_right (mem_filter.mp ht).2)
      simpa using e
    have a2 : (∑ t ∈ dead I g a, M t) = 2*(dead I g a).card := by
      have e := sum_congr (s₁:=dead I g a) (s₂:=dead I g a) (f:=M) (g:=fun _ => (2:ℕ))
        rfl (fun t ht => ite_eq_left (mem_filter.mp ht).2)
      simpa [Nat.mul_comm] using e
    have dis : Disjoint (live I g a) (dead I g a) := by
      exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_filter.mp h').2
    rw [show (∑ t ∈ I.image g, N t) = I.card from (card_eq_sum_card_image g I).symm,
      ← partition I g a,sum_union dis,a1,a2,sat]
  exact ((sum_eq_sum_iff_of_le le).mp sum x hx).symm

theorem singleton (ha : ∀ i, a i ≠ 0)
    (sat : (live I g a).card + 2*(dead I g a).card = I.card)
    {x : ℝ} (hx : x ∈ live I g a) :
    ∃ i ∈ I, g i = x ∧ (I.filter fun j => g j = x) = {i} ∧ weight I g a x = a i := by
  obtain ⟨h,hz⟩ := mem_filter.mp hx
  obtain ⟨i,hi⟩ := card_eq_one.mp ((exact_cost ha sat x h).trans (ite_eq_right hz))
  have m := mem_filter.mp (show i ∈ I.filter fun j => g j=x by rw [hi]; simp)
  exact ⟨i,m.1,m.2,hi,by rw [weight,hi,sum_singleton]⟩

theorem opposite (ha : ∀ i, a i ≠ 0)
    (sat : (live I g a).card + 2*(dead I g a).card = I.card)
    {x : ℝ} (hx : x ∈ dead I g a) :
    ∃ i j, i ≠ j ∧ (I.filter fun l => g l = x) = {i,j} ∧ a j = -a i := by
  obtain ⟨h,hz⟩ := mem_filter.mp hx
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp ((exact_cost ha sat x h).trans (ite_eq_left hz))
  rw [weight,e,sum_pair ne] at hz
  exact ⟨i,j,ne,e,eq_neg_of_add_eq_zero_right hz⟩

#print axioms exact_cost
#print axioms singleton
#print axioms opposite
end RegularDissection.EvenAngles.Support
