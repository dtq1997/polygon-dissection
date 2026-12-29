import EvenAngles.Width29
import Mathlib.LinearAlgebra.Dimension.Constructions

/- even-angles.md §4.1. The two supports consist of the degrees with
   nonzero coefficients. u and v record the vanished groups separately
   for the two orientations, since an equal degree can occur in both. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset Submodule
variable {V : Type*} [AddCommGroup V] [LinearOrder V] [Module ℚ V]
  {s t u v : Finset V} {d k : ℕ} {θ : Fin d → V}

omit [LinearOrder V] in
private theorem anchored {W : Submodule ℚ V} {x : V}
    (h : ∀ i ∈ s, i-x ∈ W) : directions s ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  change i-j ∈ W
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem (h i hi) (h j hj)

omit [LinearOrder V] in
private theorem dim_le (li : LinearIndependent ℚ θ) (g : Finset V)
    (inside : ∀ i, θ i ∈ Submodule.span ℚ (g : Set V)) : d ≤ g.card := by
  have h : Submodule.span ℚ (Set.range θ) ≤ Submodule.span ℚ (g : Set V) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside i)
  have h' := Submodule.finrank_mono h
  rw [finrank_span_eq_card li, Fintype.card_fin] at h'
  exact h'.trans (finrank_span_finset_le_card (R:=ℚ) g)

private theorem base_span {x : V} {g : Finset V}
    (sub : (s.erase x).image (· - x) ⊆ g) :
    directions s ≤ Submodule.span ℚ (g : Set V) := by
  apply anchored (x:=x)
  intro i hi
  by_cases h : i=x
  · rw [h,sub_self]; exact zero_mem _
  exact Submodule.subset_span (sub (mem_image.mpr ⟨i,mem_erase.mpr ⟨h,hi⟩,rfl⟩))

private theorem extend {x : V} (hx : x ∈ s) {g : Finset V}
    (main : directions s ≤ Submodule.span ℚ (g : Set V))
    (extra : u.image (· - x) ⊆ g) :
    directions (s ∪ u) ≤ Submodule.span ℚ (g : Set V) := by
  apply anchored (x:=x)
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact main (Submodule.subset_span ⟨i,h,x,hx,rfl⟩)
  exact Submodule.subset_span (extra (mem_image.mpr ⟨i,h,rfl⟩))

theorem with_base (hs : s.Nonempty) (ht : t.Nonempty)
    (same : directions s = directions t) (li : LinearIndependent ℚ θ)
    (mem : ∀ i, θ i ∈ directions (s ∪ u) ⊔ directions (t ∪ v)) :
    d+1 ≤ s.card + u.card + v.card := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  let A := (s.erase x).image (· - x)
  let B := u.image (· - x)
  let C := v.image (· - y)
  let G := A ∪ B ∪ C
  have root : directions s ≤ Submodule.span ℚ (G : Set V) :=
    base_span (x:=x) (fun _ h => mem_union_left _ (mem_union_left _ h))
  have cover : directions (s ∪ u) ⊔ directions (t ∪ v) ≤ Submodule.span ℚ (G : Set V) :=
    sup_le (extend hx root (fun _ h => mem_union_left _ (mem_union_right _ h)))
      (extend hy (same ▸ root) (fun _ h => mem_union_right _ h))
  have hd := dim_le li G fun i => cover (mem i)
  have hA : A.card ≤ s.card-1 := card_image_le.trans (card_erase_of_mem hx).le
  have hB : B.card ≤ u.card := card_image_le
  have hC : C.card ≤ v.card := card_image_le
  have hG : G.card ≤ (A ∪ B).card + C.card := card_union_le _ _
  have hAB := card_union_le A B
  have := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  omega

theorem all_zero (pos : (u ∪ v).Nonempty) (li : LinearIndependent ℚ θ)
    (mem : ∀ i, θ i ∈ directions u ⊔ directions v) :
    d+1 ≤ u.card+v.card := by
  obtain ⟨x,hx⟩ := pos
  let g := ((u ∪ v).erase x).image (· - x)
  have mono {p q : Finset V} (h : p ⊆ q) : directions p ≤ directions q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,j,hj,rfl⟩
    exact Submodule.subset_span ⟨i,h hi,j,h hj,rfl⟩
  have h : directions u ⊔ directions v ≤ directions (u ∪ v) :=
    sup_le (mono subset_union_left) (mono subset_union_right)
  have hg : directions (u ∪ v) ≤ Submodule.span ℚ (g : Set V) :=
    base_span (x:=x) (by exact Finset.Subset.refl _)
  have hd := dim_le li g fun i => hg (h (mem i))
  have hc : g.card ≤ (u ∪ v).card-1 := card_image_le.trans (card_erase_of_mem hx).le
  have hp := card_pos.mpr (show (u ∪ v).Nonempty from ⟨x,hx⟩)
  have := card_union_le u v
  omega

theorem two_orientations (hu : u.Nonempty) (hv : v.Nonempty)
    (li : LinearIndependent ℚ θ)
    (mem : ∀ i, θ i ∈ directions u ⊔ directions v) :
    d+2 ≤ u.card+v.card := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  let A := (u.erase x).image (· - x)
  let B := (v.erase y).image (· - y)
  have h : directions u ⊔ directions v ≤ Submodule.span ℚ (↑(A ∪ B) : Set V) :=
    sup_le (base_span (x:=x) (fun _ h => mem_union_left _ h))
      (base_span (x:=y) (fun _ h => mem_union_right _ h))
  have hd := dim_le li (A ∪ B) (fun i => h (mem i))
  have hA : A.card ≤ u.card-1 := card_image_le.trans (card_erase_of_mem hx).le
  have hB : B.card ≤ v.card-1 := card_image_le.trans (card_erase_of_mem hy).le
  have hp := card_pos.mpr (show u.Nonempty from ⟨x,hx⟩)
  have hq := card_pos.mpr (show v.Nonempty from ⟨y,hy⟩)
  have := card_union_le A B
  omega

#print axioms two_orientations

variable [IsOrderedAddMonoid V] {K : Type*} [CommRing K] [IsDomain K]
  {a b c e : V → K}

private theorem other_nonempty (hs : s.Nonempty) (ha : ∀ i ∈ s, a i ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) (eq : coeff s a b = coeff t c e) : t.Nonempty := by
  obtain ⟨z,hz,_⟩ := extreme hs ha hb 0
  rw [eq] at hz
  obtain ⟨i,hi,_⟩ := realized hz
  exact ⟨i,hi⟩

/-- Either orientation can be used as the base. If the estimate is
    sharp with nonempty support, the two support sizes must agree. -/
theorem count (ha : ∀ i ∈ s, a i ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0)
    (hc : ∀ i ∈ t, c i ≠ 0) (he : ∀ i ∈ t, e i ≠ 0)
    (eq : coeff s a b = coeff t c e) (pos : (s ∪ t ∪ u ∪ v).Nonempty)
    (cost : s.card+t.card+2*(u.card+v.card) ≤ k)
    (li : LinearIndependent ℚ θ)
    (mem : ∀ i, θ i ∈ directions (s ∪ u) ⊔ directions (t ∪ v)) :
    2*(d+1) ≤ k ∧ (k=2*(d+1) → s.card=t.card ∧ s.card+t.card+2*(u.card+v.card)=k) := by
  by_cases h : s.Nonempty
  · have h' := other_nonempty h ha hb eq
    have same := directions_eq ha hb hc he eq
    have l := with_base h h' same li mem
    have r := with_base (u:=v) (v:=u) h' h same.symm li (fun i => by rw [sup_comm]; exact mem i)
    omega
  have h' : ¬ t.Nonempty := fun ht => h (other_nonempty ht hc he eq.symm)
  rw [not_nonempty_iff_eq_empty] at h h'
  subst s t
  simp only [empty_union,card_empty] at pos cost mem ⊢
  have low : d+1 ≤ u.card+v.card := all_zero pos li mem
  constructor
  · exact (Nat.mul_le_mul_left 2 low).trans (by simpa using cost)
  intro sharp
  refine ⟨True.intro,le_antisymm cost ?_⟩
  rw [sharp,zero_add,zero_add]
  exact Nat.mul_le_mul_left 2 low

#print axioms with_base
#print axioms all_zero
#print axioms count
end RegularDissection.EvenAngles.Support
