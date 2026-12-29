import EvenAngles.All29
import EvenAngles.Zero29

/- Combine the two six-piece cases with the argument for eight
   and more pieces. All data are those of the original dissection. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open Finset RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n 2 f)
  {Q : Set ℂ} {a : ℂ} {c : Bool}

theorem six (L : Model n Q q.b q.mult q.tr) (hn : 5≤n) (ho : Odd n) : False := by
  obtain ⟨a,ha⟩ := q.centred (by decide) (q.balance_of_model L hn ho)
  have split : q.side false = univ ∨ q.side true = univ ∨
      ∃ i l : Fin 2, q.I = {i} ∧ q.Iᶜ = {l} ∧ i ≠ l := by
    simp only [side,Bool.false_eq_true,ite_false,ite_true]
    by_cases h₀ : (0 : Fin 2) ∈ q.I <;> by_cases h₁ : (1 : Fin 2) ∈ q.I
    · left; ext x; fin_cases x <;> simp [h₀,h₁]
    · right; right; exact ⟨0,1,by ext x; fin_cases x <;> simp [h₀,h₁],
        by ext x; fin_cases x <;> simp [h₀,h₁],by decide⟩
    · right; right; exact ⟨1,0,by ext x; fin_cases x <;> simp [h₀,h₁],
        by ext x; fin_cases x <;> simp [h₀,h₁],by decide⟩
    · right; left; ext x; fin_cases x <;> simp [h₀,h₁]
  rcases split with h|h|⟨i,l,hi,hl,hne⟩
  · exact q.same_impossible L hn ho ha h
  · exact q.same_impossible L hn ho ha h
  · exact q.mixed_sum L hn ha hi hl hne (total_W L.shape hn 0)

end RegularDissection.EvenAngles.Pairs

namespace RegularDissection.EvenAngles
open Pentagon

theorem standard_bound {n k d : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
    {θ : Fin d → ℝ} (h : Dissects (OddFour.polygon n) P f)
    (hn : 5≤n) (ho : Odd n) (hk : 6≤k) (he : Even k)
    (hr : ∀ i, relative f (θ i)) (hi : independent θ) : d ≤ k/2 - 2 := by
  have u := first_bound h hn (by omega) hr hi
  by_contra! bad
  obtain ⟨l,hl⟩ := he
  have hd : k = 2*(d+1) := by omega
  obtain ⟨q,hq⟩ := equality_pairs h hn ho hk hd hr hi
  obtain ⟨L⟩ := q.paired_model h hq
  rcases show d = 2 ∨ 3≤d by omega with rfl|h₃
  · exact q.six L hn ho
  · exact q.large L hn ho h₃

#print axioms standard_bound
end RegularDissection.EvenAngles
