import Mathlib.Tactic.LinearCombination
import EvenAngles.Integral29

/- §3.2. Only existence of a solution over ℚ is needed. Apply a rational
   linear map fixing 1 to the coefficients, then clear denominators. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open AddMonoidAlgebra

variable {K : Type*} [CommRing K]
abbrev rev : R K →+* R K := flip (RingHom.id K)
def embed (K : Type*) [CommRing K] : R ℤ →+* R K := mapRingHom ℝ (Int.castRingHom K)

@[simp] theorem embed_term (x : ℝ) (z : ℤ) : embed K (single x z) = single x (z : K) := by
  simp [embed,mapRingHom_single]

theorem embed_injective [CharZero K] : Function.Injective (embed K) := by
  intro A B h
  apply AddMonoidAlgebra.ext
  ext x
  have e := congrArg (fun a : R K => a.coeff x) h
  simpa [embed,coeff_mapRingHom] using e

theorem embed_rev (A : R ℤ) : embed K (rev A) = rev (embed K A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [rev]
  | add a b ha hb => simp [ha,hb]

def send (φ : ℝ →ₗ[ℚ] ℚ) : R ℝ →+ R ℚ where
  toFun w := ofCoeff (w.coeff.mapRange φ (map_zero φ))
  map_zero' := by apply AddMonoidAlgebra.ext; ext; simp
  map_add' := by intros; apply AddMonoidAlgebra.ext; ext; simp

variable (φ : ℝ →ₗ[ℚ] ℚ)

theorem send_term (x : ℝ) (r : ℝ) : send φ (single x r) = single x (φ r) := by
  apply AddMonoidAlgebra.ext
  ext y
  simp [send,Finsupp.single_apply]

theorem send_rev (F : R ℝ) : send φ (rev F) = rev (send φ F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b => simp [rev,send_term]
  | add a b ha hb => simp [ha,hb]

theorem send_mul (A : R ℤ) (F : R ℝ) :
    send φ (embed ℝ A * F) = embed ℚ A * send φ F := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul,ha,hb]
  | single x z =>
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add,map_add,ha,hb]
    | single y r =>
      rw [embed_term,embed_term,single_mul_single,send_term,send_term,single_mul_single,
        ← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

theorem rational_solution (A B : R ℤ) (F : R ℝ)
    (h : embed ℝ A * F + embed ℝ B * rev F = 1) :
    ∃ H : R ℚ, embed ℚ A * H + embed ℚ B * rev H = 1 := by
  have nz : (1 : ℝ) ∉ (⊥ : Submodule ℚ ℝ) := by simp
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem nz
  let ψ := (f 1)⁻¹ • f
  have one : ψ 1 = 1 := by simp [ψ,hf]
  have e := congrArg (send ψ) h
  rw [map_add,send_mul,send_mul,send_rev,one_def,send_term,one,← one_def] at e
  exact ⟨_,e⟩

theorem clear (H : R ℚ) :
    ∃ (m : ℕ) (G : R ℤ), 0<m ∧ embed ℚ G = (m : R ℚ) * H := by
  induction H using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1,0,by decide,by simp⟩
  | single x r =>
    refine ⟨r.den,single x r.num,r.den_pos,?_⟩
    rw [embed_term]
    apply AddMonoidAlgebra.ext
    ext y
    rw [scale_coeff]
    by_cases h : y=x
    · simp [h,Rat.den_mul_eq_num]
    simp [h]
  | add a b ha hb =>
    obtain ⟨m,G,hm,hG⟩ := ha
    obtain ⟨l,H,hl,hH⟩ := hb
    refine ⟨m*l,l*G + m*H,Nat.mul_pos hm hl,?_⟩
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hG,hH,Nat.cast_mul]
    ring

theorem integral_solution (A B : R ℤ) (F : R ℝ)
    (h : embed ℝ A * F + embed ℝ B * rev F = 1) :
    ∃ m : ℕ, 0<m ∧ ∃ G : R ℤ, A*G + B*rev G = (m : R ℤ) := by
  obtain ⟨H,hH⟩ := rational_solution A B F h
  obtain ⟨m,G,hm,hG⟩ := clear H
  refine ⟨m,hm,G,embed_injective (K:=ℚ) ?_⟩
  rw [map_add,map_mul,map_mul,embed_rev,hG,map_mul,map_natCast,map_natCast]
  linear_combination (m : R ℚ) * hH

#print axioms rational_solution
#print axioms integral_solution
end RegularDissection.EvenAngles.Series
