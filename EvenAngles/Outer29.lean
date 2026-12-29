import EvenAngles.Transform29

/- The three required evaluations of the outer frame. As in Libra's
   Hepta/Pairing and SignedRelation, use the rotation stabilizer of the
   frame, now for arbitrary n. See LICENSE-Libra and NOTICE-Libra. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series.Scale
open RegThree RegThree.Boundary Function AddMonoidAlgebra
open scoped ComplexConjugate
variable (s : Scale) {n : ℕ}

theorem wave_neg (j : ℕ) : s.wave j (-1) = (-1 : R ℂ)^j := by
  have h : ((↑(-1:Circle) : ℂ))^2 = 1 := by simp
  change single (s.deg (-1)) ((↑(-1:Circle):ℂ)^j) = _
  rw [s.torsion (by decide : 0<2) h,Circle.coe_neg,Circle.coe_one]
  change scalar ((-1:ℂ)^j) = _
  rw [map_pow,map_neg,map_one]

theorem T_count (hn : 0<n) (j : ℕ)
    (h : ∀ y : Circle, (y:ℂ)^n = 1 → s.wave j y = 1) :
    s.T j (indicator n) = n := by
  have he (y : Circle) : s.wave j y⁻¹ * scalar (conj (indicator n y)) =
      scalar (indicator n y) := by
    by_cases hy : (y:ℂ)^n = 1
    · rw [wave_inv,h y hy]
      simp [indicator_eq,hy]
    simp [indicator_eq,hy]
  simp_rw [T,he]
  rw [← map_finsum _ (indicator_count hn).1,(indicator_count hn).2,map_natCast]

def rot (n : ℕ) : Circle := ⟨root n,by
  change root n ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,root,cis_norm]⟩

theorem T_vanish (hn : 5≤n) : s.T 1 (indicator n) = 0 := by
  have pos : 0<n := by omega
  have hr : (↑(rot n):ℂ)^n = 1 := (root_primitive pos).pow_eq_one
  have h (y : Circle) : indicator n (y*rot n) = indicator n y := by
    rw [indicator_eq,indicator_eq,Circle.coe_mul,mul_pow,hr,mul_one]
  have e := s.T_shift 1 (rot n) (indicator n)
  simp_rw [h] at e
  have hw : s.wave 1 (rot n) ≠ 1 := by
    intro eq
    have u := congrArg (total (K:=ℂ)) eq
    have ne := (root_primitive pos).ne_one (by omega)
    simp [wave,total,liftNCRingHom_single,rot,ne] at u
  exact (mul_eq_zero.mp (show (s.wave 1 (rot n) - 1) * s.T 1 (indicator n) = 0 by
    rw [sub_mul,one_mul,← e,sub_self])).resolve_left (sub_ne_zero.mpr hw)

theorem T_outer (hn : 0<n) (j m : ℕ) :
    s.T j (outer n 0 m) =
      scalar (conj (root n ^ m - 1)) *
        (s.T j (indicator n) + (-1:R ℂ)^m * ((-1:R ℂ)^j * s.T j (indicator n))) := by
  have hf := (indicator_count hn).1
  have hg : HasFiniteSupport (fun y => indicator n (-y)) :=
    HasFiniteSupport.comp_of_injective (g:=Neg.neg) (f:=indicator n) neg_injective hf
  have shift := s.T_shift j (-1) (indicator n)
  simp only [mul_neg_one,wave_neg] at shift
  unfold outer
  simp only [Nat.zero_add,pow_one,pow_zero,one_pow]
  rw [T_scalar,T_add _ _ hf (hg.fun_mul_right (fun _ => (-1:ℂ)^m)),T_scalar,shift]
  simp only [map_pow,map_neg,map_one]

theorem outer_first (hn : 5≤n) : s.T 1 (outer n 0 1) = 0 := by
  rw [T_outer _ (by omega),T_vanish _ hn]
  simp

theorem outer_second (hn : 5≤n) : s.T 0 (outer n 0 2) =
    scalar (conj (root n ^ 2 - 1) * (n+n:ℂ)) := by
  have h : 0<n := by omega
  rw [T_outer _ h,T_count _ h 0 (fun _ hy => (s.wave_root h hy).2)]
  rw [map_mul scalar,map_add scalar,map_natCast]
  simp

theorem outer_nth (hn : 5≤n) (ho : Odd n) : s.T n (outer n 0 1) =
    scalar (conj (root n - 1) * (n+n:ℂ)) := by
  have h : 0<n := by omega
  rw [T_outer _ h,T_count _ h n (fun _ hy => (s.wave_root h hy).1),ho.neg_one_pow]
  rw [map_mul scalar,map_add scalar,map_natCast]
  simp

theorem nonzero (hn : 5≤n) {m : ℕ} (hm : 0<m) (hlt : m<n) :
    conj (root n ^ m - 1) * (n+n:ℂ) ≠ 0 := by
  have ne := (root_primitive (show 0<n by omega)).pow_ne_one_of_pos_of_lt hm.ne' hlt
  exact mul_ne_zero ((map_ne_zero _).mpr (sub_ne_zero.mpr ne)) (by rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega))

#print axioms outer_first
#print axioms outer_second
#print axioms outer_nth
end RegularDissection.EvenAngles.Series.Scale
