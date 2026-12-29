import EvenAngles.NoLoss29

/- §4.2–4.3. Prescribe all phases on an affinely independent set,
   up to a common phase. The evaluation is defined on the whole ring. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series
open AddMonoidAlgebra Finset
open scoped ComplexConjugate

variable {S : Finset ℝ}

theorem prescribe (hs : Support.separates S) (a : S → ℝ) :
    ∃ (L : ℝ →+ ℝ) (b : ℝ), ∀ x : S, L x = b + a x := by
  choose f c hc using fun i : S => hs i i.property
  let L : ℝ →+ ℝ := {
    toFun := fun x => ∑ i : S, (f i x : ℝ) * a i
    map_zero' := by simp
    map_add' := by intros; simp [add_mul,sum_add_distrib] }
  refine ⟨L,∑ i : S, (c i:ℝ) * a i,fun x => ?_⟩
  have h (i : S) : (f i x : ℝ) * a i = (c i:ℝ) * a i + if i=x then a i else 0 := by
    rw [hc i x x.property]
    by_cases he : i=x
    · subst i; simp [add_mul]
    simp [he,show (x:ℝ) ≠ i from fun m => he (Subtype.ext m.symm)]
  change (∑ i : S, (f i x : ℝ)*a i) = _
  simp_rw [h,sum_add_distrib]
  simp

def character (L : ℝ →+ ℝ) : Multiplicative ℝ →* ℂ where
  toFun x := Circle.exp (L x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [Circle.exp_add]

def evaluate (L : ℝ →+ ℝ) : R ℂ →+* ℂ :=
  liftNCRingHom (RingHom.id ℂ) (character L) (fun _ _ => Commute.all ..)

theorem evaluate_single (L : ℝ →+ ℝ) (x : ℝ) (z : ℂ) :
    evaluate L (single x z) = z * (Circle.exp (L x) : ℂ) := by
  rw [evaluate,liftNCRingHom_single]
  rfl

theorem evaluate_scalar (L : ℝ →+ ℝ) (z : ℂ) : evaluate L (Scale.scalar z) = z := by
  change evaluate L (single 0 z) = z
  rw [evaluate_single]
  simp

theorem evaluate_flip (L : ℝ →+ ℝ) (A : R ℂ) :
    evaluate L (Series.flip (starRingEnd ℂ) A) = conj (evaluate L A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a b =>
    rw [flip_term,evaluate_single,evaluate_single,map_neg,Circle.exp_neg,map_mul,
      ← Complex.inv_eq_conj (Circle.norm_coe _)]
    simp

theorem unit_phases {ι : Type*} [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    ∃ t : ι → ℂ, (∀ i, ‖t i‖ = 1) ∧ ∑ i, t i = 0 := by
  let d := Fintype.card ι
  have hd : 2 ≤ d := h
  have hζ := RegThree.root_primitive (show 0<d by omega)
  let t (i : Fin d) := RegThree.root d ^ i.val
  have hz : ∑ i, t i = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => RegThree.root d ^ i)]
    exact hζ.geom_sum_eq_zero hd
  let e := Fintype.equivFin ι
  refine ⟨fun i => t (e i),fun i => ?_,(Equiv.sum_comp e t).trans hz⟩
  unfold t
  rw [norm_pow,hζ.norm'_eq_one (by omega),one_pow]

theorem vanish (hs : Support.separates S) (size : 2≤S.card) (a : ℝ → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ = 1) :
    ∃ L : ℝ →+ ℝ, evaluate L (∑ x ∈ S, single x (a x)) = 0 := by
  obtain ⟨t,ht,hz⟩ := unit_phases (ι:=↥S) (by simpa using size)
  let q (i : S) : Circle := ⟨t i / a i,by
    change t i / a i ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,ht,ha i i.property,div_one]⟩
  obtain ⟨L,b,e⟩ := prescribe hs (fun i => Complex.arg (q i))
  refine ⟨L,?_⟩
  have val (i : S) : evaluate L (single (i:ℝ) (a i)) = (Circle.exp b:ℂ) * t i := by
    have nz : a i ≠ 0 := norm_ne_zero_iff.mp (by rw [ha i i.property]; exact one_ne_zero)
    rw [evaluate_single,e,Circle.exp_add,Circle.exp_arg,Circle.coe_mul,mul_left_comm]
    change _ * (a i * (t i / a i)) = _
    rw [mul_div_cancel₀ _ nz]
  rw [map_sum,← sum_attach]
  change (∑ i : S, evaluate L (single (i:ℝ) (a i))) = _
  simp_rw [val,← mul_sum,hz,mul_zero]

#print axioms vanish
#print axioms evaluate_flip
end RegularDissection.EvenAngles.Series
