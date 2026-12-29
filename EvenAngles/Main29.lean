import EvenAngles.Standard29
import EvenAngles.Move29
import EvenAngles.Rescale29

/- Main theorem of proofs/even-angles.md, §1. A closed regular n-gon
   has arbitrary positive circumradius and arbitrary isometric placement.
   The rank is the largest number of independent relative angles. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Pentagon Set
open scoped ComplexConjugate
variable {n k d : ℕ} {P T : Set Plane} {f : Fin k → Plane ≃ᵢ Plane} {θ : ℝ}

def IsRegular (T : Set Plane) (n : ℕ) : Prop :=
  ∃ (r : ℝ) (_ : 0 < r) (g : Plane ≃ᵢ Plane),
    T = (fun x => g (r • x)) '' OddFour.polygon n

def sizes (f : Fin k → Plane ≃ᵢ Plane) : Set ℕ :=
  { d | ∃ θ : Fin d → ℝ, (∀ i, relative f (θ i)) ∧ independent θ }

def angleRank (f : Fin k → Plane ≃ᵢ Plane) : ℕ := sSup (sizes f)

theorem imp_even_angles (hT : IsRegular T n) (h : Dissects T P f)
    (hn : 5≤n) (ho : Odd n) (hk : 6≤k) (he : Even k)
    {θ : Fin d → ℝ} (hr : ∀ i, relative f (θ i)) (hi : independent θ) :
    d ≤ k/2 - 2 := by
  obtain ⟨r,hr',g,rfl⟩ := hT
  have h' := move h g.symm
  obtain ⟨Q,b,hb,hrel⟩ := rescale h' r⁻¹ (inv_pos.mpr hr')
  simp only [image_image,IsometryEquiv.symm_apply_apply,inv_smul_smul₀ hr'.ne',
    image_id'] at hb
  exact standard_bound hb hn ho hk he (fun i => hrel _ (relative_move g.symm (hr i))) hi

theorem greatest_and_bound (hT : IsRegular T n) (h : Dissects T P f)
    (hn : 5≤n) (ho : Odd n) (hk : 6≤k) (he : Even k) :
    IsGreatest (sizes f) (angleRank f) ∧ angleRank f ≤ k/2 - 2 := by
  have nz : (sizes f).Nonempty :=
    ⟨0,fun _ => 0,fun i => Fin.elim0 i,fun _ _ _ => funext fun i => Fin.elim0 i⟩
  have ub : k/2 - 2 ∈ upperBounds (sizes f) := by
    rintro d ⟨θ,hr,hi⟩
    exact imp_even_angles hT h hn ho hk he hr hi
  have bd : BddAbove (sizes f) := ⟨_,ub⟩
  exact ⟨⟨Nat.sSup_mem nz bd,fun _ hmem => le_csSup bd hmem⟩,csSup_le nz ub⟩

theorem angleRank_le (hT : IsRegular T n) (h : Dissects T P f)
    (hn : 5≤n) (ho : Odd n) (hk : 6≤k) (he : Even k) :
    angleRank f ≤ k/2 - 2 :=
  (greatest_and_bound hT h hn ho hk he).2

theorem pentagon_six {f : Fin 6 → Plane ≃ᵢ Plane} (hT : IsRegular T 5)
    (h : Dissects T P f) : angleRank f ≤ 1 :=
  angleRank_le hT h (by decide) (by decide) (by decide) (by decide)

#check imp_even_angles
#check angleRank_le
#print axioms imp_even_angles
#print axioms greatest_and_bound
#print axioms angleRank_le
#print axioms pentagon_six
end RegularDissection.EvenAngles
