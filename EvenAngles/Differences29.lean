import EvenAngles.Sharp29

/- All nonzero differences occur at most once. In the area branch,
   use the integral counts, including even multiplicities. -/
noncomputable section
namespace RegularDissection.EvenAngles.Support
open Finset
variable {S : Finset ℝ} {K : Type*} [CommRing K]

theorem at_pair (hs : separates S) (a b : ℝ → K) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    coeff S a b (x-y) = a x * b y := by
  unfold coeff
  rw [sum_eq_single_of_mem (x,y) (mem_product.mpr ⟨hx,hy⟩)]
  · exact ite_eq_left rfl
  rintro ⟨i,j⟩ hij ne
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  apply ite_eq_right
  intro eq
  obtain ⟨rfl,rfl⟩ := hs.unique hx hy hi hj hne (show i-j=x-y from eq)
  exact ne rfl

theorem diagonal (a b : ℝ → K) :
    coeff S a b 0 = ∑ x ∈ S, a x * b x := by
  rw [coeff,sum_product]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx]
  · simp
  intro y _ h
  exact ite_eq_right (fun e => h (sub_eq_zero.mp e).symm)

theorem directions_off {T : Finset ℝ} {a b c e : ℝ → K}
    (hs : separates S) (hn : ∀ x ∈ S, ∀ y ∈ S, a x * b y ≠ 0)
    (eq : ∀ z, z ≠ 0 → coeff S a b z = coeff T c e z) :
    directions S ≤ directions T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  change i-j ∈ directions T
  by_cases h : i=j
  · rw [h,sub_self]; exact zero_mem _
  have ne := hn i hi j hj
  rw [← at_pair hs a b hi hj h,eq _ (sub_ne_zero.mpr h)] at ne
  exact Submodule.subset_span (realized ne)

variable {d k : ℕ} {I : Finset (Fin k)} {g : Fin k → ℝ} {θ : Fin d → ℝ}
open Series

def mult (I : Finset (Fin k)) (g : Fin k → ℝ) := weight I g (fun _ => (1:ℤ))

theorem mult_card (I : Finset (Fin k)) (g : Fin k → ℝ) (x : ℝ) :
    mult I g x = ((I.filter fun i => g i=x).card:ℤ) := by
  simp [mult,weight]

theorem mult_live (I : Finset (Fin k)) (g : Fin k → ℝ) :
    live I g (fun _ => (1:ℤ)) = I.image g := by
  apply filter_true_of_mem
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  change mult I g (g i) ≠ 0
  rw [mult_card]
  apply Nat.cast_ne_zero.mpr
  apply Nat.ne_of_gt
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem coeff_counts (I : Finset (Fin k)) (g : Fin k → ℝ) (z : ℝ) :
    (counts I g ℤ * rev (counts I g ℤ)).coeff z =
      coeff (I.image g) (mult I g) (mult I g) z := by
  rw [counts,rev,product_coeff,product,mult_live]
  rfl

namespace Sharp
variable [DecidableEq K] {a : Fin k → K}

theorem multiplicity (h : Sharp I g a θ) (x : ℝ) (hx : x ∈ I.image g) :
    mult I g x = 1 ∨ mult I g x = 2 := by
  rw [mult_card,exact_cost h.nz h.cost x hx]
  split <;> simp

theorem small (h : Sharp I g a θ) {z : ℝ} (hz : z ≠ 0) :
    0 ≤ coeff (I.image g) (mult I g) (mult I g) z ∧
    coeff (I.image g) (mult I g) (mult I g) z ≤ 4 := by
  by_cases hc : coeff (I.image g) (mult I g) (mult I g) z = 0
  · simp [hc]
  obtain ⟨x,hx,y,hy,rfl⟩ := realized hc
  rw [at_pair h.full _ _ hx hy (sub_ne_zero.mp hz)]
  rcases h.multiplicity x hx with e|e <;> rcases h.multiplicity y hy with f|f <;>
    norm_num [e,f]

theorem off_eq (h : Sharp I g a θ) (hk : 6≤k)
    (div : (k:R ℤ) ∣ counts I g ℤ * rev (counts I g ℤ) -
      counts Iᶜ g ℤ * rev (counts Iᶜ g ℤ)) (z : ℝ) (hz : z ≠ 0) :
    coeff (I.image g) (mult I g) (mult I g) z =
      coeff (Iᶜ.image g) (mult Iᶜ g) (mult Iᶜ g) z := by
  have m := (dvd_coeff _ _).mp div z
  rw [AddMonoidAlgebra.coeff_sub,_root_.sub_apply,coeff_counts,coeff_counts] at m
  have l := h.small hz
  have r := h.swap.small hz
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have m' := dvd_neg.mpr m
    rw [neg_sub] at m'
    have := Int.le_of_dvd (sub_pos.mpr e) m'
    omega
  have := Int.le_of_dvd (sub_pos.mpr e) m
  omega

#print axioms off_eq
end Sharp
end RegularDissection.EvenAngles.Support
