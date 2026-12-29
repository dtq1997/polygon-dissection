import EvenAngles.System29

/- Average the two rows before taking real parts. Both right sides
   refer to the very same frame. At degree zero use the reversal of
   exponents alone, with no conjugation of the coefficients. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Series Series.Scale AddMonoidAlgebra Finset
open scoped ComplexConjugate
namespace Series

def realPart (z : ℂ) : R ℂ →+ R ℝ where
  toFun H := ofCoeff (H.coeff.mapRange (fun a => (a / (z+z)).re) (by simp))
  map_zero' := by apply AddMonoidAlgebra.ext; ext; simp
  map_add' := by intros; apply AddMonoidAlgebra.ext; ext; simp [add_div]

variable (z : ℂ)

theorem real_term (x : ℝ) (a : ℂ) :
    realPart z (single x a) = single x ((a/(z+z)).re) := by
  apply AddMonoidAlgebra.ext
  ext t
  by_cases h : t=x <;> simp [h,realPart]

theorem real_rev (H : R ℂ) : realPart z (rev H) = rev (realPart z H) := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [rev,real_term]
  | add a b ha hb => simp [ha,hb]

theorem real_translate (x : ℝ) (H : R ℂ) :
    realPart z (single x 1 * H) = single x 1 * realPart z H := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [single_mul_single,real_term]
  | add a b ha hb => simp only [mul_add,map_add,ha,hb]

variable {k : ℕ} (I : Finset (Fin k)) (g : Fin k → ℝ)

theorem real_counts (H : R ℂ) :
    realPart z (counts I g ℂ * H) = counts I g ℝ * realPart z H := by
  simp only [counts,terms,sum_mul,map_sum,real_translate]

theorem rev_counts : rev (Series.flip (starRingEnd ℂ) (counts I g ℂ)) = counts I g ℂ := by
  simp [counts,terms,rev]

theorem average {X Y : R ℂ} (hz : z ≠ 0)
    (h : system (counts I g ℂ) (counts Iᶜ g ℂ) (scalar z) X Y) :
    ∃ F : R ℝ, counts I g ℝ * F + counts Iᶜ g ℝ * rev F = 1 := by
  have flipRow := congrArg (rev (K:=ℂ)) h.2
  have fixed : rev (scalar z) = scalar z := by
    change rev (single 0 z) = single 0 z
    simp [rev]
  rw [map_add,map_mul,map_mul,rev_counts,rev_counts,fixed] at flipRow
  let H := X + rev Y
  have e : counts I g ℂ * H + counts Iᶜ g ℂ * rev H = single 0 (z+z) := by
    have rr : rev (rev Y) = Y := twice (σ:=RingHom.id ℂ) (fun _ => rfl) Y
    unfold H
    rw [map_add,rr,single_add]
    change _ = scalar z + scalar z
    linear_combination h.1 + flipRow
  have nz : z + z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hz
  have a := congrArg (realPart z) e
  rw [map_add,real_counts,real_counts,real_rev,real_term,div_self nz,Complex.one_re,← one_def] at a
  exact ⟨_,a⟩

end Series

namespace system
variable {A B X Y U : R ℂ}

theorem eliminate_first (h : system A B U X Y) :
    (A * Series.flip (starRingEnd ℂ) A - B * Series.flip (starRingEnd ℂ) B) * X =
      (Series.flip (starRingEnd ℂ) A - B) * U := by
  linear_combination Series.flip (starRingEnd ℂ) A * h.1 - B * h.2

theorem eliminate_second (h : system A B U X Y) :
    (A * Series.flip (starRingEnd ℂ) A - B * Series.flip (starRingEnd ℂ) B) * Y =
      (A - Series.flip (starRingEnd ℂ) B) * U := by
  linear_combination A * h.2 - Series.flip (starRingEnd ℂ) B * h.1

theorem homogeneous (h : system A B 0 X Y)
    (hne : X ≠ 0 ∨ Y ≠ 0) :
    A * Series.flip (starRingEnd ℂ) A = B * Series.flip (starRingEnd ℂ) B := by
  apply sub_eq_zero.mp
  rcases hne with x|y
  · exact (mul_eq_zero.mp (h.eliminate_first.trans (mul_zero _))).resolve_right x
  exact (mul_eq_zero.mp (h.eliminate_second.trans (mul_zero _))).resolve_right y

theorem normalized (h : system A B U X Y) (hu : U ≠ 0)
    (eq : A * Series.flip (starRingEnd ℂ) A = B * Series.flip (starRingEnd ℂ) B) :
    B = Series.flip (starRingEnd ℂ) A := by
  have e := h.eliminate_first
  rw [eq,sub_self,zero_mul] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hu)).symm

#print axioms homogeneous
#print axioms normalized
#print axioms Series.average
end system
end RegularDissection.EvenAngles
