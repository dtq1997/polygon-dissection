import Mathlib.Algebra.Field.ZMod
import EvenAngles.Ring29

/- The integral group ring of real degrees. A prime divisor of a common
   denominator stays prime here, by reduction of every coefficient. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open AddMonoidAlgebra

def total {K : Type*} [CommRing K] : R K →+* K :=
  liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.all ..)

theorem nat_ne {p : ℕ} (hp : p ≠ 0) : (p : R ℤ) ≠ 0 := by
  intro h
  have e := congrArg (total (K:=ℤ)) h
  simp [hp] at e

theorem scale_coeff {K : Type*} [CommRing K] (m : ℕ) (D : R K) (x : ℝ) :
    ((m : R K)*D).coeff x = (m : K)*D.coeff x := by
  induction m with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ,add_mul,ih]

theorem dvd_coeff (m : ℕ) (D : R ℤ) :
    (m : R ℤ) ∣ D ↔ ∀ x, (m : ℤ) ∣ D.coeff x := by
  constructor
  · rintro ⟨C,rfl⟩ x
    rw [scale_coeff]
    exact dvd_mul_right _ _
  intro h
  let C : R ℤ := ofCoeff (D.coeff.mapRange (fun z => z / (m : ℤ)) (Int.zero_ediv _))
  refine ⟨C,?_⟩
  apply AddMonoidAlgebra.ext
  ext x
  rw [scale_coeff]
  simp only [C,Finsupp.mapRange_apply]
  exact (Int.mul_ediv_cancel' (h x)).symm

def reduce (p : ℕ) : R ℤ →+* R (ZMod p) := mapRingHom ℝ (Int.castRingHom (ZMod p))

theorem mod_zero (p : ℕ) (D : R ℤ) : reduce p D = 0 ↔ (p : R ℤ) ∣ D := by
  rw [dvd_coeff]
  constructor
  · intro h x
    have e := congrArg (fun f : R (ZMod p) => f.coeff x) h
    simpa [reduce,coeff_mapRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] using e
  intro h
  apply AddMonoidAlgebra.ext
  ext x
  simpa [reduce,coeff_mapRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] using h x

theorem remove_denominator (G C : R ℤ) (m : ℕ) (D : R ℤ)
    (hm : 0 < m) (eq : D * G = (m : R ℤ) * C)
    (prim : ∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p : R ℤ) ∣ G) :
    (m : R ℤ) ∣ D := by
  induction m using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    by_cases he : m=1
    · simp [he]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have : Fact p.Prime := ⟨hp⟩
    have hz : reduce p D * reduce p G = 0 := by
      rw [← map_mul,mod_zero,eq]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast hd) _
    have ng : reduce p G ≠ 0 := mt (mod_zero p G).mp (prim p hp hd)
    obtain ⟨D',hD⟩ := (mod_zero p D).mp ((mul_eq_zero.mp hz).resolve_right ng)
    obtain ⟨q,hq⟩ := hd
    have hpos : 0<q := Nat.pos_of_ne_zero (by rintro rfl; simp [hq] at hm)
    have hlt : q<m := by rw [hq]; exact (lt_mul_of_one_lt_left hpos hp.one_lt)
    have heq : D' * G = (q : R ℤ)*C := by
      rw [hD,hq,Nat.cast_mul,mul_assoc,mul_assoc] at eq
      exact mul_left_cancel₀ (nat_ne hp.ne_zero) eq
    have hqD := ih q hlt D' hpos heq (fun r hr hrq =>
      prim r hr (dvd_trans hrq (by rw [hq]; exact dvd_mul_left _ _)))
    rw [hD,hq,Nat.cast_mul]
    exact mul_dvd_mul_left _ hqD

#print axioms remove_denominator
end RegularDissection.EvenAngles.Series
