import EvenAngles.Clear29

/- §3.2, Lemma 1. Minimize over all scaled integral solutions.
   A common prime factor would give a smaller solution. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open AddMonoidAlgebra

theorem smallest (A B : R ℤ) (F : R ℝ)
    (h : embed ℝ A * F + embed ℝ B * rev F = 1) :
    ∃ (m : ℕ) (G : R ℤ), 0<m ∧ A*G + B*rev G = (m : R ℤ) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p : R ℤ) ∣ G := by
  classical
  have ex := integral_solution A B F h
  let m := Nat.find ex
  obtain ⟨hm,G,e⟩ := Nat.find_spec ex
  refine ⟨m,G,hm,e,?_⟩
  change A*G + B*rev G = (m : R ℤ) at e
  change 0<m at hm
  rintro p hp ⟨q,hq⟩ ⟨T,rfl⟩
  have hpos : 0<q := Nat.pos_of_ne_zero (by rintro rfl; simp [hq] at hm)
  have hlt : q<m := by rw [hq]; exact lt_mul_of_one_lt_left hpos hp.one_lt
  refine Nat.find_min ex hlt ⟨hpos,T,?_⟩
  rw [hq,Nat.cast_mul,map_mul,map_natCast] at e
  apply mul_left_cancel₀ (nat_ne hp.ne_zero)
  rw [← e]
  ring

theorem total_rev (G : R ℤ) : total (rev G) = total G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [total,rev,liftNCRingHom_single]
  | add a b ha hb => simp [ha,hb]

theorem divides {k : ℕ} (A B : R ℤ) (F : R ℝ)
    (sum : total A + total B = (k : ℤ))
    (h : embed ℝ A * F + embed ℝ B * rev F = 1) :
    (k : R ℤ) ∣ A * rev A - B * rev B := by
  obtain ⟨m,G,hm,e,prim⟩ := smallest A B F h
  have km : k ∣ m := by
    have htot := congrArg (total (K:=ℤ)) e
    rw [map_add,map_mul,map_mul,total_rev,← add_mul,sum,map_natCast] at htot
    exact Int.natCast_dvd_natCast.mp ⟨total G,htot.symm⟩
  have eq := eliminate (σ:=RingHom.id ℤ) (fun _ => rfl) e
  rw [map_natCast,mul_comm _ (m : R ℤ),mul_comm B (m : R ℤ),← mul_sub] at eq
  exact dvd_trans (Nat.cast_dvd_cast km) (remove_denominator G _ m _ hm eq prim)

theorem divides_each {k : ℕ} (A B : R ℤ) (F : R ℝ)
    (sum : total A + total B = (k : ℤ))
    (h : embed ℝ A * F + embed ℝ B * rev F = 1) (x : ℝ) :
    (k : ℤ) ∣ (A * rev A - B * rev B).coeff x :=
  (dvd_coeff _ _).mp (divides A B F sum h) x

#print axioms smallest
#print axioms divides
#print axioms divides_each
end RegularDissection.EvenAngles.Series
