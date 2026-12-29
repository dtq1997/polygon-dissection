import EvenAngles.FirstBound29

/- §4.1. A point of a finite set can be singled out by an affine
   functional if deleting it reduces the dimension. Use the entire
   image of one orientation, including the groups that disappeared. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset Submodule
variable {d : ℕ} {θ : Fin d → ℝ} {S U : Finset ℝ}

def separates (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∃ (f : ℝ →ₗ[ℚ] ℚ) (b : ℚ), ∀ u ∈ S,
    f u = b + if u=x then 1 else 0

theorem separates.subset {T : Finset ℝ} (h : separates S) (ht : T ⊆ S) :
    separates T := by
  intro x hx
  obtain ⟨f,b,e⟩ := h x (ht hx)
  exact ⟨f,b,fun y hy => e y (ht hy)⟩

theorem separates.unique (h : separates S) {x y u v : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hne : x ≠ y) (eq : u-v = x-y) : u=x ∧ v=y := by
  obtain ⟨f,b,e⟩ := h x hx
  have he := congrArg f eq
  rw [map_sub,map_sub,e u hu,e v hv,e x hx,e y hy,ite_eq_left rfl,ite_eq_right hne.symm] at he
  have hux : u = x := by
    by_contra bad
    rw [ite_eq_right bad] at he
    split at he <;> linarith
  exact ⟨hux,sub_right_inj.mp (hux ▸ eq : x-v=x-y)⟩

theorem subspace_le {W : Submodule ℚ ℝ} {x : ℝ}
    (h : ∀ i ∈ S, i-x ∈ W) : directions S ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  change i-j ∈ W
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem (h i hi) (h j hj)

theorem generate_dim (li : LinearIndependent ℚ θ) (hx : S.Nonempty)
    (mem : ∀ i, θ i ∈ directions S ⊔ span ℚ (U : Set ℝ)) : d+1 ≤ S.card + U.card := by
  obtain ⟨x,hx⟩ := hx
  let A := (S.erase x).image (· - x)
  let G := A ∪ U
  have le : directions S ⊔ span ℚ (U : Set ℝ) ≤ span ℚ (G : Set ℝ) := by
    apply sup_le _ (span_mono (show (U : Set ℝ) ⊆ (G : Set ℝ) from fun _ h => mem_union_right _ h))
    apply subspace_le (x:=x)
    intro y hy
    by_cases e : y=x
    · rw [e,sub_self]; exact zero_mem _
    exact subset_span (mem_union_left U (mem_image.mpr ⟨y,mem_erase.mpr ⟨e,hy⟩,rfl⟩))
  have h : span ℚ (Set.range θ) ≤ span ℚ (G : Set ℝ) :=
    span_le.mpr (by rintro _ ⟨i,rfl⟩; exact le (mem i))
  have bd := (finrank_mono h).trans (finrank_span_finset_le_card (R:=ℚ) G)
  rw [finrank_span_eq_card li,Fintype.card_fin] at bd
  have hG : G.card ≤ A.card + U.card := card_union_le _ _
  have hA : A.card ≤ S.card - 1 := card_image_le.trans (card_erase_of_mem hx).le
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

theorem tight_separates (li : LinearIndependent ℚ θ)
    (mem : ∀ i, θ i ∈ directions S ⊔ span ℚ (U : Set ℝ))
    (cost : S.card + U.card ≤ d+1) : separates S := by
  intro x hx
  by_cases hn : (S.erase x).Nonempty
  · obtain ⟨y,hy⟩ := hn
    have ne : x-y ∉ directions (S.erase x) := by
      intro inSpan
      have le : directions S ≤ directions (S.erase x) := by
        apply subspace_le (x:=y)
        intro z hz
        by_cases h : z=x
        · rwa [h]
        exact subset_span ⟨z,mem_erase.mpr ⟨h,hz⟩,y,hy,rfl⟩
      have b := generate_dim (U:=U) li ⟨y,hy⟩ (fun i => (sup_le_sup_right le _) (mem i))
      rw [card_erase_of_mem hx] at b
      have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
      omega
    obtain ⟨f,nz,ker⟩ := Submodule.exists_le_ker_of_notMem ne
    let g := (f (x-y))⁻¹ • f
    have one : g (x-y) = 1 := by simp only [g,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ nz]
    refine ⟨g,g y,fun z hz => ?_⟩
    by_cases h : z=x
    · rw [h,ite_eq_left rfl,← one,map_sub]; abel
    have e : f (z-y) = 0 := ker (subset_span ⟨z,mem_erase.mpr ⟨h,hz⟩,y,hy,rfl⟩)
    have eq : g (z-y) = 0 := by simp [g,e]
    rw [ite_eq_right h,add_zero]
    exact sub_eq_zero.mp ((map_sub g z y).symm.trans eq)
  refine ⟨0,-1,fun z hz => ?_⟩
  have h : z=x := by_contra fun h => hn ⟨z,mem_erase.mpr ⟨h,hz⟩⟩
  simp [h]

#print axioms tight_separates
#print axioms separates.unique
end RegularDissection.EvenAngles.Support
