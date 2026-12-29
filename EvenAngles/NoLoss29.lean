import EvenAngles.Differences29

/- §4.2. Equality off the origin gives equality of the full direction
   spans. Each orientation then needs d+1 distinct degrees, leaving
   no room for any repeated term. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support.Sharp
open Series Finset
variable {k d : ℕ} {I : Finset (Fin k)} {g : Fin k → ℝ} {θ : Fin d → ℝ}
  {K : Type*} [CommRing K] [DecidableEq K] {a : Fin k → K}

theorem full_same (h : Sharp I g a θ) (hk : 6≤k)
    (div : (k:R ℤ) ∣ counts I g ℤ * rev (counts I g ℤ) -
      counts Iᶜ g ℤ * rev (counts Iᶜ g ℤ)) :
    directions (I.image g) = directions (Iᶜ.image g) := by
  have nz {J : Finset (Fin k)} (e : Sharp J g a θ) (x) (hx : x ∈ J.image g) :
      mult J g x ≠ 0 := by rcases e.multiplicity x hx with t|t <;> omega
  have eq := h.off_eq hk div
  exact le_antisymm
    (directions_off h.full (fun x hx y hy => mul_ne_zero (nz h x hx) (nz h y hy)) eq)
    (directions_off h.swap.full (fun x hx y hy =>
      mul_ne_zero (nz h.swap x hx) (nz h.swap y hy)) (fun z hz => (eq z hz).symm))

theorem need (h : Sharp I g a θ) (hd : 0<d)
    (same : directions (I.image g) = directions (Iᶜ.image g)) :
    d+1 ≤ (I.image g).card := by
  have one (i) : θ i ∈ directions (I.image g) := by
    have u := h.mem i
    rwa [← same,sup_idem] at u
  have non : (I.image g).Nonempty := by
    by_contra e
    let i : Fin d := ⟨0,hd⟩
    have he : θ i ∈ (⊥ : Submodule ℚ ℝ) :=
      ((subspace_le (S:=I.image g) (W:=⊥) (x:=0)
        (fun x hx => (e ⟨x,hx⟩).elim)) (one i))
    rw [Submodule.mem_bot] at he
    exact h.li.ne_zero i he
  simpa using generate_dim (U:=∅) h.li non (fun i => Submodule.mem_sup_left (one i))

theorem all_single (h : Sharp I g a θ) (hd : 0<d)
    (same : directions (I.image g) = directions (Iᶜ.image g)) :
    (I.image g).card = d+1 ∧ ∀ x ∈ I.image g, mult I g x = 1 := by
  have u := h.need hd same
  have v := h.swap.need hd (by rw [compl_compl]; exact same.symm)
  have card : I.card + Iᶜ.card = k := by simp
  have bound := h.bound
  have a1 : (I.image g).card ≤ I.card := card_image_le
  have a2 : (Iᶜ.image g).card ≤ Iᶜ.card := card_image_le
  have eq : (I.image g).card = I.card := by omega
  have inj := card_image_iff.mp eq
  refine ⟨by omega,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have e : I.filter (fun j => g j = g i) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    exact ⟨fun hj => inj hj.1 hi hj.2,by rintro rfl; exact ⟨hi,rfl⟩⟩
  rw [mult_card,e,card_singleton,Nat.cast_one]

theorem count_eq (h : Sharp I g a θ) (hk : 6≤k) (hd : 0<d)
    (div : (k:R ℤ) ∣ counts I g ℤ * rev (counts I g ℤ) -
      counts Iᶜ g ℤ * rev (counts Iᶜ g ℤ)) :
    counts I g ℤ * rev (counts I g ℤ) = counts Iᶜ g ℤ * rev (counts Iᶜ g ℤ) := by
  have same := h.full_same hk div
  obtain ⟨r,hr⟩ := h.all_single hd same
  obtain ⟨l,hl⟩ := h.swap.all_single hd (by rw [compl_compl]; exact same.symm)
  apply AddMonoidAlgebra.ext
  ext z
  rw [coeff_counts,coeff_counts]
  by_cases e : z=0
  · rw [e,diagonal,diagonal]
    have u : (∑ x ∈ I.image g, mult I g x * mult I g x) = ∑ _x ∈ I.image g, (1:ℤ) :=
      sum_congr rfl fun x hx => by rw [hr x hx,one_mul]
    have v : (∑ x ∈ Iᶜ.image g, mult Iᶜ g x * mult Iᶜ g x) = ∑ _x ∈ Iᶜ.image g, (1:ℤ) :=
      sum_congr rfl fun x hx => by rw [hl x hx,one_mul]
    rw [u,v]
    simp [r,l]
  exact h.off_eq hk div z e

#print axioms count_eq
end RegularDissection.EvenAngles.Support.Sharp
