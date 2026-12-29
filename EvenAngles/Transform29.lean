import EvenAngles.Branches29
import EvenAngles.Rows29

/- Adapted from Libra's Hepta/Weights.lean and Rate.lean, Apache-2.0.
   https://github.com/yingqi-z20/congruent-polygon-dissections/tree/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/heptagon5/formal/Hepta
   Changes: retain all real degrees simultaneously and conjugate the
   measured endpoint moment. This makes the translation correction at
   exponent zero use exactly the first transform.
   See LICENSE-Libra and NOTICE-Libra in this directory. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open Function Finset Complex AddMonoidAlgebra
open scoped ComplexConjugate

structure Scale where
  L : ℝ →ₗ[ℚ] ℝ
  red : Support.reduces L

namespace Scale
variable (s : Scale)

def deg (y : Circle) : ℝ := s.L (Complex.arg y)

theorem deg_mul (a b : Circle) : s.deg (a*b) = s.deg a + s.deg b := by
  have e : Circle.exp (arg (a*b : Circle)) = Circle.exp (arg a + arg b) := by
    rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg,Circle.exp_arg]
  obtain ⟨z,hz⟩ := Circle.exp_eq_exp.mp e
  have h0 : s.L (2*Real.pi) = 0 := (s.red _).mpr ⟨1,by simp⟩
  unfold deg
  rw [hz,← zsmul_eq_mul,map_add,map_add,map_zsmul,h0,smul_zero,add_zero]

@[simp] theorem deg_one : s.deg 1 = 0 := by simp [deg]

@[simp] theorem deg_inv (a : Circle) : s.deg a⁻¹ = -s.deg a := by
  have e := s.deg_mul a⁻¹ a
  rw [inv_mul_cancel,deg_one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem deg_pow (a : Circle) (n : ℕ) : s.deg (a^n) = n * s.deg a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,deg_mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem torsion {a : Circle} {n : ℕ} (hn : 0<n) (h : (a:ℂ)^n = 1) : s.deg a = 0 := by
  have he : a^n = 1 := Circle.ext (by rw [Circle.coe_pow,Circle.coe_one,h])
  have e := s.deg_pow a n
  rw [he,deg_one] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

abbrev scalar : ℂ →+* R ℂ := singleZeroRingHom

def wave (m : ℕ) : Circle →* R ℂ where
  toFun y := single (s.deg y) ((y:ℂ)^m)
  map_one' := by simp [← one_def]
  map_mul' x y := by simp [single_mul_single,mul_pow,deg_mul]

theorem wave_inv (m : ℕ) (y : Circle) :
    s.wave m y⁻¹ = Series.flip (starRingEnd ℂ) (s.wave m y) := by
  simp [wave,← inv_eq_conj (Circle.norm_coe y)]

theorem wave_root {y : Circle} {n : ℕ} (hn : 0<n) (h : (y:ℂ)^n=1) :
    s.wave n y = 1 ∧ s.wave 0 y = 1 := by
  simp [wave,s.torsion hn h,h,← one_def]

def T (m : ℕ) (f : Circle → ℂ) :=
  ∑ᶠ y, s.wave m y⁻¹ * scalar (conj (f y))

variable {f g : Circle → ℂ}

theorem T_fin (m : ℕ) (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun y => s.wave m y⁻¹ * scalar (conj (f y))) :=
  ((hf.comp (map_zero (starRingEnd ℂ))).comp (map_zero scalar)).fun_mul_right _

theorem T_sum {ι : Type*} [Fintype ι] (m : ℕ) {F : ι → Circle → ℂ}
    (h : ∀ i, HasFiniteSupport (F i)) :
    s.T m (fun y => ∑ i, F i y) = ∑ i, s.T m (F i) := by
  simp only [T,map_sum,mul_sum]
  exact finsum_sum_comm _ _ (fun i _ => T_fin s m (h i))

theorem T_add (m : ℕ) (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    s.T m (fun y => f y + g y) = s.T m f + s.T m g := by
  simp only [T,map_add,mul_add]
  exact finsum_add_distrib (s.T_fin m hf) (s.T_fin m hg)

theorem T_shift (m : ℕ) (u : Circle) (f : Circle → ℂ) :
    s.T m (fun y => f (y*u)) = s.wave m u * s.T m f := by
  unfold T
  rw [← finsum_comp_equiv (Equiv.mulRight u⁻¹),mul_finsum]
  simp [mul_assoc]

theorem T_scalar (m : ℕ) (a : ℂ) (f : Circle → ℂ) :
    s.T m (fun y => a * f y) = scalar (conj a) * s.T m f := by
  rw [T,T,mul_finsum]
  simp only [map_mul,mul_left_comm]

theorem T_translation (f : Circle → ℂ) :
    s.T 0 (fun y => (y:ℂ) * f y) = s.T 1 f := by
  unfold T
  apply finsum_congr
  intro y
  rw [map_mul,map_mul,← mul_assoc]
  congr 1
  change single _ ((↑y⁻¹:ℂ)^0) * single 0 _ = single _ ((↑y⁻¹:ℂ)^1)
  rw [single_mul_single,add_zero,pow_zero,pow_one,one_mul,← inv_eq_conj (Circle.norm_coe y)]
  simp

#print axioms T_shift
#print axioms T_translation
end Scale
end RegularDissection.EvenAngles.Series
