import EvenAngles.Extend

noncomputable section
namespace RegularDissection.EvenAngles
open Finset
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {β : ι → ℂ}

theorem seed_exists (hdim : 3 ≤ Fintype.card ι)
    (hu : ∀ i, β i * conj (β i) = 1) (hd : Function.Injective (fun i => β i ^ 3)) :
    ∃ w, Seed univ β w := by
  classical
  have hh : 2 < #(univ : Finset ι) := by rw [card_univ]; exact hdim
  obtain ⟨i,j,k,_,_,_,hij,hik,hjk⟩ := two_lt_card_iff.mp hh
  have aux (s : Finset ι) : ∃ w, Seed (s ∪ {i,j,k}) β w := by
    induction s using Finset.induction_on with
    | empty => simpa using initial hu hd hij hik hjk
    | @insert l s _ ih =>
      rw [insert_union]
      by_cases hl : l ∈ s ∪ ({i,j,k} : Finset ι)
      · rw [insert_eq_of_mem hl]
        exact ih
      obtain ⟨w,hw⟩ := ih
      exact hw.insert (i:=i) (j:=j) (by simp) (by simp) hl
        (fun h => hij.symm (hd (congrArg (· ^ 3) h))) (fun l => left_ne_zero_of_mul_eq_one (hu l))
  simpa using aux univ

#print axioms seed_exists
end RegularDissection.EvenAngles
