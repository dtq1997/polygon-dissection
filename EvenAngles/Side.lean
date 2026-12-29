import EvenAngles.Moments

/- Only two side midpoints with distinct projections are needed.
   The functions W,W' are evaluated at the same point for the two
   coordinate moments. Their values can vary from side to side. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → ℂ} {I : Finset ι}

def edge (I : Finset ι) (β : ι → ℂ) (a p : ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, z i ≠ 0) →
    ∃ W W' : ℂ, W + W' = 1 ∧
      rows I z (p - a*W - conj a*W') ∧
      rows I (fun i => z i / β i) (conj p - conj a*W - a*W')

theorem projected {a p : ℂ} (h : edge I β a p)
    {z : ι → ℂ} (hz : ∀ i, z i ≠ 0)
    (h₁ : ∀ R, rows I z R → R=0) (h₂ : ∀ R, rows I (fun i => z i / β i) R → R=0) :
    p + conj p = a + conj a := by
  obtain ⟨W,W',hw,e,f⟩ := h z hz
  linear_combination (h₁ _ e) + (h₂ _ f) + (a+conj a)*hw

/-- In §5.2 divide the moments and both normal sums by the side length.
    Coordinates use the symmetry axis as the real axis. -/
def two_edges (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ∃ (I : Finset ι) (β : ι → ℂ) (a p q : ℂ),
    (∀ i, β i * conj (β i) = 1) ∧ Function.Injective (fun i => β i ^ 3) ∧
    p + conj p ≠ q + conj q ∧ edge I β a p ∧ edge I β a q

theorem two_edges.impossible (h : two_edges ι) (hdim : 3 ≤ Fintype.card ι) : False := by
  obtain ⟨I,β,_,_,_,hu,hd,hpq,hp,hq⟩ := h
  obtain ⟨z,hz,h₁,h₂⟩ := common_zero I hdim hu hd
  exact hpq ((projected hp hz h₁ h₂).trans (projected hq hz h₁ h₂).symm)

#print axioms two_edges.impossible
end RegularDissection.EvenAngles
