import EvenAngles.Blocks

/- These are the two rows of §5.2 with the original Laurent variables z.
   The same choice z works for all outer sides simultaneously. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → ℂ}

def rows (I : Finset ι) (z : ι → ℂ) (R : ℂ) : Prop :=
  ∃ E F : ℂ,
    (1 + 2*(∑ i ∈ I, z i))*E + (1 + 2*(∑ i ∈ Iᶜ, (z i)⁻¹))*F = R ∧
    (1 + 2*(∑ i ∈ Iᶜ, z i))*E + (1 + 2*(∑ i ∈ I, (z i)⁻¹))*F = R

def value (I : Finset ι) (w : Params → ι → ℂ) (p : Params) (i : ι) :=
  if i ∈ I then p.1 / w p i else -(p.1 / w p i)

theorem substitute {I : Finset ι} {w : Params → ι → ℂ} {p : Params} {R : ℂ}
    (h : rows I (value I w p) R) : (blocks I w).eqs p R := by
  have e₁ : (∑ i ∈ I, value I w p i) = p.1 * (blocks I w).a p := by
    simp only [blocks,mul_sum]
    exact sum_congr rfl fun i hi => by simp [value,hi,div_eq_mul_inv]
  have e₂ : (∑ i ∈ I, (value I w p i)⁻¹) = (blocks I w).b p / p.1 := by
    simp only [blocks,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun i hi => by simp [value,hi,div_eq_mul_inv]
  have e₃ : (∑ i ∈ Iᶜ, value I w p i) = p.1 * (blocks I w).c p := by
    simp only [blocks,mul_neg,mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [value,mem_compl.mp hi,div_eq_mul_inv]
  have e₄ : (∑ i ∈ Iᶜ, (value I w p i)⁻¹) = (blocks I w).e p / p.1 := by
    simp only [blocks,div_eq_mul_inv,neg_mul,sum_mul,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [value,mem_compl.mp hi,div_eq_mul_inv]
  obtain ⟨E,F,he,hf⟩ := h
  refine ⟨E,F,?_,?_⟩
  · simpa only [e₁,e₄,← mul_assoc,← mul_div_assoc] using he
  · simpa only [e₂,e₃,← mul_assoc,← mul_div_assoc] using hf

theorem common_zero (I : Finset ι) (hdim : 3 ≤ Fintype.card ι)
    (hu : ∀ i, β i * conj (β i) = 1) (hd : Function.Injective (fun i => β i ^ 3)) :
    ∃ z : ι → ℂ, (∀ i, z i ≠ 0) ∧ (∀ R, rows I z R → R = 0) ∧
      (∀ R, rows I (fun i => z i / β i) R → R = 0) := by
  obtain ⟨p,w,hw,ht,h₁,h₂⟩ := common_values I hdim hu hd
  refine ⟨value I w p,?_,fun R h => h₁ R (substitute h),?_⟩
  · intro i
    unfold value
    split
    · exact div_ne_zero ht (hw i)
    exact neg_ne_zero.mpr (div_ne_zero ht (hw i))
  · intro R h
    have he : (fun i => value I w p i / β i) = value I (fun p l => β l * w p l) p := by
      funext i
      simp only [value]
      split <;> simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,mul_assoc]
    rw [he] at h
    exact h₂ R (substitute h)

#print axioms common_zero
end RegularDissection.EvenAngles
