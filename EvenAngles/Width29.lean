import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/- even-angles.md §4.1. Both the complex and the modular equation use
   differences of degrees. Break ties inside each extremal fibre, with
   no choice of perturbation and no limiting argument. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset
namespace Support

variable {V K : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  [Module ℚ V] [CommRing K] [IsDomain K]
  {s t : Finset V} {a b c e : V → K}

def coeff (s : Finset V) (a b : V → K) (z : V) : K :=
  ∑ ij ∈ s ×ˢ s, if ij.1 - ij.2 = z then a ij.1 * b ij.2 else 0

omit [IsOrderedAddMonoid V] [Module ℚ V] [IsDomain K] in
theorem realized {z : V} (h : coeff s a b z ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i-j=z := by
  by_contra! hn
  apply h
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  exact ite_eq_right (hn i hi j hj)

/-- A nonzero coefficient realizes the full width, even in positive
    characteristic and even if the supplied functional is constant. -/
theorem extreme (hs : s.Nonempty) (ha : ∀ i ∈ s, a i ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) (f : V →ₗ[ℚ] ℚ) :
    ∃ z, coeff s a b z ≠ 0 ∧ ∀ i ∈ s, ∀ j ∈ s, f (i-j) ≤ f z := by
  obtain ⟨u,hu,hu'⟩ := exists_max_image s f hs
  obtain ⟨v,hv,hv'⟩ := exists_min_image s f hs
  let top := s.filter fun x => f x = f u
  let bot := s.filter fun x => f x = f v
  obtain ⟨x,hx,hx'⟩ := exists_max_image top id ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨y,hy,hy'⟩ := exists_min_image bot id ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨xs,fx⟩ := mem_filter.mp hx
  obtain ⟨ys,fy⟩ := mem_filter.mp hy
  refine ⟨x-y,?_,fun i hi j hj => ?_⟩
  · unfold coeff
    rw [sum_eq_single_of_mem (x,y) (mem_product.mpr ⟨xs,ys⟩)]
    · simpa only [ite_true] using mul_ne_zero (ha x xs) (hb y ys)
    rintro ⟨i,j⟩ hij ne
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    apply ite_eq_right
    intro eq
    change i-j=x-y at eq
    have de := congrArg f eq
    rw [map_sub,map_sub,fx,fy] at de
    have hi' : i ≤ x := hx' i (mem_filter.mpr ⟨hi, by linarith [hu' i hi,hv' j hj]⟩)
    have hj' : y ≤ j := hy' j (mem_filter.mpr ⟨hj, by linarith [hu' i hi,hv' j hj]⟩)
    have ey : i-y=x-y := le_antisymm (sub_le_sub hi' le_rfl)
      (eq ▸ (sub_le_sub (le_refl i) hj' : i-j ≤ i-y))
    have ei : i=x := sub_left_inj.mp ey
    subst i
    exact ne (Prod.ext rfl (sub_right_inj.mp eq))
  · rw [map_sub,map_sub,fx,fy]
    exact sub_le_sub (hu' i hi) (hv' j hj)

def directions (s : Finset V) : Submodule ℚ V :=
  Submodule.span ℚ {z | ∃ i ∈ s, ∃ j ∈ s, i-j=z}

theorem le_of_coeff (ha : ∀ i ∈ s, a i ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0)
    (eq : coeff s a b = coeff t c e) : directions s ≤ directions t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  by_contra hn
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem
    (show i-j ∉ directions t from hn)
  have flat : ∀ z, coeff s a b z ≠ 0 → f z = 0 := by
    intro z hz
    rw [eq] at hz
    exact ker (Submodule.subset_span (realized hz))
  obtain ⟨z,hz,bound⟩ := extreme ⟨i,hi⟩ ha hb f
  have h₁ := bound i hi j hj
  have h₂ := bound j hj i hi
  rw [← neg_sub i j, map_neg] at h₂
  exact ne (by linarith [flat z hz])

theorem directions_eq (ha : ∀ i ∈ s, a i ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0)
    (hc : ∀ i ∈ t, c i ≠ 0) (he : ∀ i ∈ t, e i ≠ 0)
    (eq : coeff s a b = coeff t c e) : directions s = directions t :=
  le_antisymm (le_of_coeff ha hb eq) (le_of_coeff hc he eq.symm)

#print axioms extreme
#print axioms directions_eq
end Support
end RegularDissection.EvenAngles
