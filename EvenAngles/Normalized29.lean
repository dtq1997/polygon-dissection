import EvenAngles.Index29

/- Rebase rotations at the two singletons. Reverse the sign of degrees
   on the reflected side. The original d independent differences still
   lie in the span, so these d new multipliers are independent. -/
noncomputable section
namespace RegularDissection.EvenAngles.Placement.Grouping
open Pentagon Finset Series Submodule
open scoped ComplexConjugate
variable {k n d : ℕ} {f : Fin k → Plane ≃ᵢ Plane} {p : ∀ i, Placement (f i)}
    (r : Grouping p n d) (s : Scale)

def base (c : Bool) := (p (r.e (.inl c))).u

def align (j : Fin k) : Circle :=
  if (p j).rev then r.base true / (p j).u else (p j).u / r.base false

def u (i : Fin d) := r.align (r.e (.inr (i,false)))

@[simp] theorem align_first (c : Bool) : r.align (r.e (.inl c)) = 1 := by
  unfold align
  rw [r.first]
  cases c <;> simp [base]

theorem align_pair (i : Fin d) (b : Bool) :
    r.align (r.e (.inr (i,b))) = if b then -(r.u i) else r.u i := by
  cases b
  · rfl
  unfold u align
  rw [r.orient,r.opposite]
  split <;> simp only [ite_true] <;> apply Circle.ext <;> simp [neg_div,div_neg]

theorem deg_pair (i : Fin d) (b : Bool) :
    s.deg (r.align (r.e (.inr (i,b)))) = s.deg (r.u i) := by
  rw [r.align_pair]
  cases b
  · rfl
  have h : -r.u i = (-1:Circle)*r.u i := Circle.ext (by simp)
  rw [ite_eq_left rfl,h,s.deg_mul,s.torsion (a:= -1) (by decide : 0<2) (by simp),zero_add]

def turns (i : Fin d) := s.deg (r.u i)

theorem in_span (j : Fin k) : s.deg (r.align j) ∈ span ℚ (Set.range (r.turns s)) := by
  obtain ⟨b|⟨i,b⟩,rfl⟩ := r.e.surjective j
  · rw [r.align_first,s.deg_one]; exact zero_mem _
  rw [r.deg_pair s]
  exact subset_span (Set.mem_range_self i)

theorem angle_span (j l : Fin k) (same : (p j).rev = (p l).rev) :
    degree p s j - degree p s l ∈ span ℚ (Set.range (r.turns s)) := by
  let W := span ℚ (Set.range (r.turns s))
  have h := W.sub_mem (r.in_span s j) (r.in_span s l)
  change s.deg (p j).u - s.deg (p l).u ∈ W
  simp only [align,same] at h
  cases b : (p l).rev
  · simp only [b,Bool.false_eq_true,ite_false,div_eq_mul_inv,s.deg_mul,s.deg_inv] at h
    convert h using 1
    abel
  simp only [b,ite_true,div_eq_mul_inv,s.deg_mul,s.deg_inv] at h
  convert W.neg_mem h using 1
  abel

theorem independent_turns {θ : Fin d → ℝ} (hr : ∀ i, relative f (θ i))
    (hi : independent θ) : LinearIndependent ℚ (r.turns s) := by
  have li := Support.lift_angles s.red hi
  have incl : span ℚ (Set.range (s.L ∘ θ)) ≤ span ℚ (Set.range (r.turns s)) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,l,hj,h⟩ := difference p (hr i)
    have e := (s.red _).mpr h
    rw [map_sub,map_sub] at e
    rw [Function.comp_apply,sub_eq_zero.mp e]
    exact r.angle_span s j l ((orientation p l j).mp hj)
  have fin : Module.Finite ℚ (span ℚ (Set.range (r.turns s))) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have bd := finrank_mono incl
  rw [finrank_span_eq_card li] at bd
  exact linearIndependent_iff_card_le_finrank_span.mpr bd

def exponent : Circle →* Multiplicative ℝ where
  toFun z := Multiplicative.ofAdd (s.deg z)
  map_one' := by rw [s.deg_one]; rfl
  map_mul' x y := by rw [s.deg_mul]; rfl

theorem free (li : LinearIndependent ℚ (r.turns s))
    (v : Fin d → ℤ) (m : ℕ) (hm : 0<m)
    (e : (∏ i, (r.u i:ℂ) ^ v i)^m = 1) : v=0 := by
  have he : ((↑(∏ i, r.u i ^ v i : Circle)):ℂ)^m = 1 := by
    let ι : Circle →* ℂ := ⟨⟨fun y => ↑y,Circle.coe_one⟩,Circle.coe_mul⟩
    change (ι (∏ i, r.u i ^ v i))^m = 1
    rw [map_prod]
    simpa only [ι,MonoidHom.coe_mk,OneHom.coe_mk,Circle.coe_zpow] using e
  have zero := s.torsion hm he
  have calcExp : exponent s (∏ i, r.u i ^ v i) = 1 := by
    change Multiplicative.ofAdd (s.deg _) = _
    rw [zero]; rfl
  rw [map_prod] at calcExp
  simp_rw [map_zpow] at calcExp
  have sum := congrArg Multiplicative.toAdd calcExp
  simp only [toAdd_prod, toAdd_zpow, toAdd_one] at sum
  have comb : ∑ i, (v i:ℚ) • r.turns s i = 0 := by
    simp only [Int.cast_smul_eq_zsmul]
    exact sum
  have hv := Fintype.linearIndependent_iff.mp li _ comb
  funext i
  exact_mod_cast hv i

#print axioms independent_turns
#print axioms free
end RegularDissection.EvenAngles.Placement.Grouping
