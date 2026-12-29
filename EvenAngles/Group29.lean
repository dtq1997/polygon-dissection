import EvenAngles.Count29

/- Pass directly from the k terms to the two supports. This is done
   before specializing to complex phases or to the parity of counts. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset
variable {V K : Type*} [AddCommGroup V] [LinearOrder V] [Module ℚ V]
  [CommRing K] [DecidableEq K] {d k : ℕ}

def weight (I : Finset (Fin k)) (g : Fin k → V) (a : Fin k → K) (x : V) :=
  ∑ i ∈ I.filter (fun i => g i = x), a i

def live (I : Finset (Fin k)) (g : Fin k → V) (a : Fin k → K) :=
  (I.image g).filter fun x => weight I g a x ≠ 0

def dead (I : Finset (Fin k)) (g : Fin k → V) (a : Fin k → K) :=
  (I.image g).filter fun x => weight I g a x = 0

variable (I : Finset (Fin k)) (g : Fin k → V) (a : Fin k → K)

omit [AddCommGroup V] [Module ℚ V] in
theorem partition : live I g a ∪ dead I g a = I.image g := by
  ext x
  simp only [live,dead,mem_union,mem_filter]
  tauto

omit [AddCommGroup V] [Module ℚ V] in
theorem cost_le (ha : ∀ i, a i ≠ 0) :
    (live I g a).card + 2*(dead I g a).card ≤ I.card := by
  let N (x : V) := (I.filter fun i => g i = x).card
  have p (x) (hx : x ∈ I.image g) : 0 < N x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have q (x) (hx : x ∈ dead I g a) : 2 ≤ N x := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hx
    have hp := p x hm
    by_contra! h
    obtain ⟨i,hi⟩ := card_eq_one.mp (show N x = 1 by omega)
    exact ha i (by simpa only [weight,hi,sum_singleton] using hz)
  have left : (live I g a).card ≤ ∑ x ∈ live I g a, N x := by
    simpa using (sum_le_sum (s:=live I g a) (f:=fun _ => 1) (g:=N)
      (fun x hx => p x (mem_filter.mp hx).1))
  have right : 2*(dead I g a).card ≤ ∑ x ∈ dead I g a, N x := by
    simpa [Nat.mul_comm] using (sum_le_sum (s:=dead I g a) (f:=fun _ => 2) (g:=N) q)
  have dis : Disjoint (live I g a) (dead I g a) := by
    exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_filter.mp h').2
  have h := Nat.add_le_add left right
  rw [← sum_union dis, partition] at h
  exact h.trans_eq (card_eq_sum_card_image g I).symm

def product (I : Finset (Fin k)) (g : Fin k → V) (a : Fin k → K) (star : K → K) :=
  coeff (live I g a) (weight I g a) (star ∘ weight I g a)

variable [IsOrderedAddMonoid V] [IsDomain K]

theorem grouped {θ : Fin d → V} (pos : 0<k) (ha : ∀ i, a i ≠ 0)
    {star : K → K} (hne : ∀ x, x ≠ 0 → star x ≠ 0)
    (eq : product I g a star = product Iᶜ g a star)
    (li : LinearIndependent ℚ θ)
    (angles : ∀ i, ∃ j l, (j ∈ I ↔ l ∈ I) ∧ θ i = g j - g l) :
    2*(d+1) ≤ k ∧
    (k=2*(d+1) → (live I g a).card=(live Iᶜ g a).card ∧
      (live I g a).card + 2*(dead I g a).card=I.card ∧
      (live Iᶜ g a).card + 2*(dead Iᶜ g a).card=Iᶜ.card ∧
      ((live I g a) = ∅ → I = ∅ ∨ Iᶜ = ∅)) := by
  have mem : ∀ i, θ i ∈ directions (I.image g) ⊔ directions (Iᶜ.image g) := by
    intro i
    obtain ⟨j,l,h,e⟩ := angles i
    by_cases hj : j ∈ I
    · exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨g j,mem_image_of_mem _ hj,g l,mem_image_of_mem _ (h.mp hj),e.symm⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨g j,mem_image_of_mem _ (mem_compl.mpr hj),
       g l,mem_image_of_mem _ (mem_compl.mpr (mt h.mpr hj)),e.symm⟩)
  have p : (live I g a ∪ live Iᶜ g a ∪ dead I g a ∪ dead Iᶜ g a).Nonempty := by
    let z : Fin k := ⟨0,pos⟩
    refine ⟨g z,?_⟩
    by_cases h : z ∈ I
    · have := mem_image_of_mem g h
      rw [← partition I g a] at this
      simp only [mem_union] at this ⊢
      tauto
    have := mem_image_of_mem g (mem_compl.mpr h)
    rw [← partition Iᶜ g a] at this
    simp only [mem_union] at this ⊢
    tauto
  have L := cost_le I g a ha
  have R := cost_le Iᶜ g a ha
  have total : I.card + Iᶜ.card = k := by simp
  have nz (J : Finset (Fin k)) (x) (hx : x ∈ live J g a) :
      weight J g a x ≠ 0 := (mem_filter.mp hx).2
  have h := count (u:=dead I g a) (v:=dead Iᶜ g a) (k:=k)
    (nz I) (fun x hx => hne _ (nz I x hx))
    (nz Iᶜ) (fun x hx => hne _ (nz Iᶜ x hx))
    eq p (by omega) li (by rw [partition,partition]; exact mem)
  refine ⟨h.1,fun sharp => ?_⟩
  obtain ⟨same,all⟩ := h.2 sharp
  refine ⟨same,by omega,by omega,?_⟩
  intro empty
  have empty' : live Iᶜ g a = ∅ := card_eq_zero.mp (same.symm.trans (by rw [empty,card_empty]))
  by_contra! both
  have ht := two_orientations
    (both.1.image g)
    (both.2.image g) li mem
  rw [← partition I g a,← partition Iᶜ g a,empty,empty',empty_union,empty_union] at ht
  omega

#print axioms cost_le
#print axioms grouped
end RegularDissection.EvenAngles.Support
