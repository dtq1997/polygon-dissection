import EvenAngles.Degrees29
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.ZMod.Basic

/- §3. The reverse map also conjugates the coefficients in the complex
   case. Compare Hepta/Grades.lean by Libra. Here a single real degree
   records all rationally independent directions at once. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open Finset AddMonoidAlgebra
abbrev R (K : Type*) [CommRing K] := AddMonoidAlgebra K ℝ

variable {K : Type*} [CommRing K] {k : ℕ}

def flip (σ : K →+* K) : R K →+* R K :=
  (mapRingHom ℝ σ).comp (mapDomainRingHom K (-(AddMonoidHom.id ℝ)))

@[simp] theorem flip_term (σ : K →+* K) (x : ℝ) (a : K) :
    flip σ (single x a) = single (-x) (σ a) := by
  simp [flip,mapDomainRingHom_apply,mapDomain_single,mapRingHom_single]

theorem twice {σ : K →+* K} (hs : Function.Involutive σ) (x : R K) :
    flip σ (flip σ x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [hs b]
  | add a b ha hb => simp [ha,hb]

theorem eliminate {σ : K →+* K} (hs : Function.Involutive σ)
    {A B F U : R K} (h : A * F + B * flip σ F = U) :
    (A * flip σ A - B * flip σ B) * F = flip σ A * U - B * flip σ U := by
  rw [← h,map_add,map_mul,map_mul,twice hs]
  ring

theorem cancel [IsDomain K] {σ : K →+* K} (hs : Function.Involutive σ)
    {A B F : R K} (h : A * F + B * flip σ F = 0) (hf : F ≠ 0) :
    A * flip σ A = B * flip σ B := by
  have e := eliminate hs h
  rw [map_zero,mul_zero,mul_zero,sub_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hf)

def terms (I : Finset (Fin k)) (g : Fin k → ℝ) (a : Fin k → K) : R K :=
  ∑ i ∈ I, single (g i) (a i)

variable (I : Finset (Fin k)) (g : Fin k → ℝ) (a : Fin k → K)

theorem coeff_terms (x : ℝ) : (terms I g a).coeff x = Support.weight I g a x := by
  simp only [terms,Support.weight,coeff_sum,_root_.sum_apply,coeff_single,
    Finsupp.single_apply,Finset.sum_filter,eq_comm]

variable [DecidableEq K]
theorem support_terms : (terms I g a).coeff.support = Support.live I g a := by
  ext x
  rw [Finsupp.mem_support_iff,coeff_terms,Support.live,mem_filter]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  by_contra hm
  apply h
  have hz : I.filter (fun i => g i=x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hm (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  rw [Support.weight,hz,sum_empty]

theorem collect :
    terms I g a = ∑ x ∈ Support.live I g a, single x (Support.weight I g a x) := by
  conv => lhs; rw [← sum_coeff_single (terms I g a)]
  rw [Finsupp.sum,support_terms]
  simp_rw [coeff_terms]

theorem product_coeff (σ : K →+* K) (z : ℝ) :
    (terms I g a * flip σ (terms I g a)).coeff z = Support.product I g a σ z := by
  rw [collect,map_sum,Finset.sum_mul_sum,Support.product,Support.coeff,Finset.sum_product]
  simp only [flip_term,single_mul_single,coeff_sum,_root_.sum_apply,coeff_single,
    Finsupp.single_apply,Function.comp_apply,sub_eq_add_neg,eq_comm]

theorem to_product {σ : K →+* K}
    (h : terms I g a * flip σ (terms I g a) =
      terms Iᶜ g a * flip σ (terms Iᶜ g a)) :
    Support.product I g a σ = Support.product Iᶜ g a σ := by
  funext z
  rw [← product_coeff,← product_coeff,h]

#print axioms eliminate
#print axioms cancel
#print axioms to_product
end RegularDissection.EvenAngles.Series
