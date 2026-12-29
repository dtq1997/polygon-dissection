import EvenAngles.Grow

/- Use the same index partition for ordinary and conjugate moments. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Filter Topology
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → ℂ}

def blocks (I : Finset ι) (w : Params → ι → ℂ) : Sums where
  a p := ∑ i ∈ I, (w p i)⁻¹
  b p := ∑ i ∈ I, w p i
  c p := -(∑ i ∈ Iᶜ, (w p i)⁻¹)
  e p := -(∑ i ∈ Iᶜ, w p i)

theorem origin (I : Finset ι) {w : Params → ι → ℂ}
    (hw : ∀ i, ContDiffAt ℂ 1 (fun p => w p i) 0)
    (hne : ∀ i, w 0 i ≠ 0) (hi : ∑ i, (w 0 i)⁻¹ ≠ 0) : (blocks I w).regular := by
  have g (s : Finset ι) : ContDiffAt ℂ 1 (fun p => ∑ i ∈ s, (w p i)⁻¹) 0 :=
    ContDiffAt.sum fun i _ => (hw i).inv (hne i)
  have f (s : Finset ι) : ContDiffAt ℂ 1 (fun p => ∑ i ∈ s, w p i) 0 :=
    ContDiffAt.sum fun i _ => hw i
  refine ⟨g I,f I,(g Iᶜ).neg,(f Iᶜ).neg,?_⟩
  intro h
  apply hi
  rw [← sum_add_sum_compl I (fun i => (w 0 i)⁻¹)]
  exact eq_neg_iff_add_eq_zero.mp h

theorem common_values (I : Finset ι) (hdim : 3 ≤ Fintype.card ι)
    (hu : ∀ i, β i * conj (β i) = 1) (hd : Function.Injective (fun i => β i ^ 3)) :
    ∃ (p : Params) (w : Params → ι → ℂ), (∀ l, w p l ≠ 0) ∧ p.1 ≠ 0 ∧
      (∀ R, (blocks I w).eqs p R → R = 0) ∧
      (∀ R, (blocks I (fun p l => β l * w p l)).eqs p R → R = 0) := by
  obtain ⟨w,hw⟩ := seed_exists hdim hu hd
  have hh : 2 < #(univ : Finset ι) := by rw [card_univ]; exact hdim
  obtain ⟨i,j,_,hi,hj,_,hij,_,_⟩ := two_lt_card_iff.mp hh
  have d : β j ≠ β i := fun h => hij.symm (hd (congrArg (· ^ 3) h))
  let v := fun p : Params => shift β w i j p.2.1 p.2.2
  let v' := fun (p : Params) l => β l * v p l
  have hs (l : ι) : ContDiffAt ℂ 1 (fun p => v p l) 0 :=
    shift_smooth (x:=fun p : Params => p.2.1) (y:=fun p => p.2.2)
      (by fun_prop) (by fun_prop) _ _ _ _ _
  have hn (l : ι) : v 0 l ≠ 0 := by simpa [v] using hw.nz l (mem_univ _)
  have h₁ : (blocks I v).regular := origin I hs hn (by simpa [v] using hw.inv)
  have h₂ : (blocks I v').regular := origin I
    (fun l => contDiffAt_const.mul (hs l))
    (fun l => mul_ne_zero (left_ne_zero_of_mul_eq_one (hu l)) (hn l))
    (by simpa [v',v] using hw.inv')
  have hex : ∀ᶠ p in 𝓝 0, ∀ l, v p l ≠ 0 :=
    eventually_all.mpr fun l => (hs l).continuousAt.eventually_ne (hn l)
  have hz : ∀ᶠ p in 𝓝 0, (∀ l, v p l ≠ 0) ∧
      (blocks I v).b p - (blocks I v).e p = p.2.1 ∧
      (blocks I v').b p - (blocks I v').e p = p.2.2 := by
    filter_upwards [hex] with p hp
    refine ⟨hp,?_⟩
    simp only [blocks,sub_neg_eq_add,sum_add_sum_compl]
    exact shift_sum hw hi hj d p.2.1 p.2.2
  obtain ⟨p,hp,ht,he⟩ := Sums.simultaneous h₁ h₂ hz
  exact ⟨p,v,hp,ht,he⟩

#print axioms common_values
end RegularDissection.EvenAngles
