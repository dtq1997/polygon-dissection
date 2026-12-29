import EvenAngles.Group29
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/- Use a rational linear projection with kernel 2πℚ. Its values are
   real numbers, so the order used in Width29 is available. There is
   no order on angles modulo a turn implicit in the construction. -/
noncomputable section
open Finset
namespace RegularDissection.EvenAngles.Support

def reduces (P : ℝ →ₗ[ℚ] ℝ) : Prop :=
  ∀ x, P x = 0 ↔ ∃ r : ℚ, x = 2*Real.pi*(r:ℝ)

theorem projection : ∃ P : ℝ →ₗ[ℚ] ℝ, reduces P := by
  let t := 2*Real.pi
  have nz : t ∉ (⊥ : Submodule ℚ ℝ) := by
    rw [Submodule.mem_bot]
    exact (mul_pos (by norm_num) Real.pi_pos).ne'
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem nz
  let g := (f t)⁻¹ • f
  have one : g t = 1 := by simp [g,hf]
  refine ⟨LinearMap.id - g.smulRight t,fun x => ?_⟩
  change x - g x • t = 0 ↔ ∃ r : ℚ, x = t*(r:ℝ)
  rw [sub_eq_zero]
  have act (r : ℚ) : r • t = t*(r:ℝ) := by rw [Rat.smul_def,mul_comm]
  constructor
  · exact fun e => ⟨g x,e.trans (act _)⟩
  rintro ⟨r,rfl⟩
  rw [← act,map_smul,one,smul_eq_mul,mul_one]

variable {d k : ℕ} {P : ℝ →ₗ[ℚ] ℝ} {θ : Fin d → ℝ}

private theorem clear_denominators (q : Fin d → ℚ) :
    ∃ (D : ℚ) (z : Fin d → ℤ), D ≠ 0 ∧ ∀ i, (z i : ℚ) = D*q i := by
  let den (i) : ℕ := (q i).den
  refine ⟨∏ i, (den i:ℚ),fun i => (q i).num * ∏ j ∈ univ.erase i, (den j:ℤ),?_,?_⟩
  · exact prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (q i).den_ne_zero)
  intro i
  push_cast
  have hd : (den i:ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have hn : ((q i).num:ℚ) = q i * den i := (div_eq_iff hd).mp (Rat.num_div_den (q i))
  rw [hn,← mul_prod_erase _ (fun j => (den j:ℚ)) (mem_univ i)]
  ring

/-- The assumption has exactly the integer coefficients and rational
    right-hand side of Closing28.independent. -/
theorem lift_angles (red : reduces P)
    (hi : ∀ z : Fin d → ℤ, ∀ r : ℚ, (∑ i, (z i:ℝ)*θ i) = 2*Real.pi*(r:ℝ) → z=0) :
    LinearIndependent ℚ (P ∘ θ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro q h i
  obtain ⟨D,z,hD,hz⟩ := clear_denominators q
  have zero : P (∑ j, (z j:ℝ)*θ j) = 0 := by
    have hu (j) : P ((z j:ℝ)*θ j) = (D*q j) • P (θ j) := by
      rw [← hz,Int.cast_smul_eq_zsmul,← zsmul_eq_mul,map_zsmul]
    rw [map_sum]
    simp_rw [hu,mul_smul]
    rw [← Finset.smul_sum]
    exact (congrArg (fun x : ℝ => D • x) h).trans (smul_zero D)
  obtain ⟨r,hr⟩ := (red _).mp zero
  have e := hz i
  rw [hi z r hr,Pi.zero_apply,Int.cast_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hD

theorem angle_bound {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (red : reduces P) (I : Finset (Fin k)) (u : Fin k → ℝ) (a : Fin k → K)
    (pos : 0<k) (ha : ∀ i, a i ≠ 0)
    {star : K → K} (hne : ∀ x, x ≠ 0 → star x ≠ 0)
    (eq : product I (P ∘ u) a star = product Iᶜ (P ∘ u) a star)
    (hi : ∀ z : Fin d → ℤ, ∀ r : ℚ, (∑ i, (z i:ℝ)*θ i) = 2*Real.pi*(r:ℝ) → z=0)
    (angles : ∀ i, ∃ j l, (j ∈ I ↔ l ∈ I) ∧ ∃ r : ℚ,
      θ i - (u j - u l) = 2*Real.pi*(r:ℝ)) : 2*(d+1) ≤ k := by
  apply (grouped I (P ∘ u) a pos ha hne eq (lift_angles red hi) ?_).1
  intro i
  obtain ⟨j,l,dir,h⟩ := angles i
  refine ⟨j,l,dir,?_⟩
  have e := (red _).mpr h
  rw [map_sub,map_sub] at e
  exact sub_eq_zero.mp e

#print axioms projection
#print axioms lift_angles
#print axioms angle_bound
end RegularDissection.EvenAngles.Support
