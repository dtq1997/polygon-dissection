import EvenAngles.Simplex29

/- §4.1. Keep the two orientation classes separate. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset Submodule
variable {k d : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    {I : Finset (Fin k)} {g : Fin k → ℝ} {a : Fin k → K} {θ : Fin d → ℝ}

structure Sharp (I : Finset (Fin k)) (g : Fin k → ℝ) (a : Fin k → K)
    (θ : Fin d → ℝ) : Prop where
  bound : k = 2*(d+1)
  nz : ∀ i, a i ≠ 0
  li : LinearIndependent ℚ θ
  mem : ∀ i, θ i ∈ directions (I.image g) ⊔ directions (Iᶜ.image g)
  same : directions (live I g a) = directions (live Iᶜ g a)
  sides : (live I g a).card = (live Iᶜ g a).card
  cost : (live I g a).card + 2*(dead I g a).card = I.card
  other : (live Iᶜ g a).card + 2*(dead Iᶜ g a).card = Iᶜ.card

theorem sharp [IsDomain K] (hd : k=2*(d+1)) (ha : ∀ i, a i ≠ 0)
    {σ : K → K} (hs : ∀ x, x ≠ 0 → σ x ≠ 0)
    (eq : product I g a σ = product Iᶜ g a σ)
    (li : LinearIndependent ℚ θ)
    (angles : ∀ i, ∃ j l, (j ∈ I ↔ l ∈ I) ∧ θ i = g j - g l) : Sharp I g a θ := by
  have nz (J : Finset (Fin k)) (x) (hx : x ∈ live J g a) : weight J g a x ≠ 0 :=
    (mem_filter.mp hx).2
  have same := directions_eq (nz I) (fun x h => hs _ (nz I x h))
    (nz Iᶜ) (fun x h => hs _ (nz Iᶜ x h)) eq
  obtain ⟨s,c,o,_⟩ := (grouped I g a (by omega) ha hs eq li angles).2 hd
  refine ⟨hd,ha,li,?_,same,s,c,o⟩
  intro i
  obtain ⟨j,l,h,e⟩ := angles i
  by_cases hm : j ∈ I
  · exact mem_sup_left (subset_span
      ⟨g j,mem_image_of_mem _ hm,g l,mem_image_of_mem _ (h.mp hm),e.symm⟩)
  exact mem_sup_right (subset_span
    ⟨g j,mem_image_of_mem _ (mem_compl.mpr hm),g l,
      mem_image_of_mem _ (mem_compl.mpr (mt h.mpr hm)),e.symm⟩)

theorem directions_mono {S T : Finset ℝ} (h : S ⊆ T) : directions S ≤ directions T := by
  apply span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact subset_span ⟨i,h hi,j,h hj,rfl⟩

theorem extras (S T : Finset ℝ) :
    ∃ U : Finset ℝ, U.card ≤ T.card ∧
      directions (S ∪ T) ≤ directions S ⊔ span ℚ (U : Set ℝ) := by
  obtain ⟨x,hx⟩ : ∃ x, S.Nonempty → x ∈ S := by
    by_cases h : S.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  refine ⟨T.image (· - x),card_image_le,subspace_le (x:=x) ?_⟩
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact mem_sup_left (subset_span ⟨i,h,x,hx ⟨i,h⟩,rfl⟩)
  exact mem_sup_right (subset_span (mem_image.mpr ⟨i,h,rfl⟩))

namespace Sharp

theorem swap (h : Sharp I g a θ) : Sharp Iᶜ g a θ := by
  refine ⟨h.bound,h.nz,h.li,?_,?_,?_,h.other,?_⟩
  · rw [compl_compl,sup_comm]
    exact h.mem
  · rw [compl_compl]; exact h.same.symm
  · rw [compl_compl]; exact h.sides.symm
  · rw [compl_compl]; exact h.cost

theorem length (h : Sharp I g a θ) :
    (live I g a).card + (dead I g a).card + (dead Iᶜ g a).card = d+1 := by
  have := h.bound
  have co := h.cost
  have co' := h.other
  have he := h.sides
  have sum : I.card + Iᶜ.card = k := by simp
  omega

theorem full (h : Sharp I g a θ) : separates (I.image g) := by
  obtain ⟨U,hu,he⟩ := extras (live Iᶜ g a) (dead Iᶜ g a)
  rw [partition,← h.same] at he
  have inc : directions (live I g a) ≤ directions (I.image g) :=
    directions_mono (filter_subset _ _)
  have sub : directions (I.image g) ⊔ directions (Iᶜ.image g) ≤
      directions (I.image g) ⊔ span ℚ (U : Set ℝ) :=
    sup_le le_sup_left (he.trans (sup_le_sup_right inc _))
  refine tight_separates h.li (fun i => sub (h.mem i)) ?_
  have hb := card_union_le (live I g a) (dead I g a)
  rw [partition] at hb
  have := h.length
  omega

theorem active (h : Sharp I g a θ) : separates (live I g a) :=
  h.full.subset (filter_subset _ _)

#print axioms full
end Sharp
end RegularDissection.EvenAngles.Support
