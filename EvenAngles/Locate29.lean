import EvenAngles.Axis29

/- Only the two singleton placements can share an inverse frame.
   For a pair, the sign is detected after taking an odd power. -/
noncomputable section
namespace RegularDissection.EvenAngles.Placement.Grouping
open Pentagon Series
open RegThree (coords)
open scoped ComplexConjugate
variable {k n d : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
  {p : ∀ i, Placement (f i)} (r : Grouping p n d) {s : Scale}

theorem pair_unique (ho : Odd n) (li : LinearIndependent ℚ (r.turns s))
    (l : Fin d) (b : Bool) (j : Fin k)
    (e : (r.align (r.e (.inr (l,b))))^n = (r.align j)^n) :
    r.e (.inr (l,b)) = j := by
  have deg := congrArg s.deg e
  rw [s.deg_pow,s.deg_pow,r.deg_pair s] at deg
  have eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr ho.pos.ne') deg
  obtain ⟨c|⟨i,c⟩,rfl⟩ := r.e.surjective j
  · rw [r.align_first,s.deg_one] at eq
    exact (li.ne_zero l eq).elim
  rw [r.deg_pair s] at eq
  have same : l=i := li.injective eq
  subst i
  by_cases bc : b=c
  · rw [bc]
  have ec := congrArg (fun z : Circle => (z:ℂ)) e
  rw [Circle.coe_pow,Circle.coe_pow,r.align_pair,r.align_pair] at ec
  have nz : ((r.u l:ℂ)^n) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have bad : -((r.u l:ℂ)^n) ≠ (r.u l:ℂ)^n := by
    intro h
    have z : 2 * (r.u l:ℂ)^n = 0 := by linear_combination -h
    exact mul_ne_zero (by norm_num) nz z
  cases b <;> cases c <;> simp [ho.neg_pow,bad,bad.symm] at bc ec

theorem locate (ho : Odd n) (li : LinearIndependent ℚ (r.turns s))
    (i j : Fin k) (hne : i ≠ j) (e : (r.align i)^n = (r.align j)^n) :
    (i = r.e (.inl false) ∧ j = r.e (.inl true)) ∨
    (i = r.e (.inl true) ∧ j = r.e (.inl false)) := by
  obtain ⟨a|⟨l,b⟩,rfl⟩ := r.e.surjective i
  case inr => exact (hne (r.pair_unique ho li l b _ e)).elim
  obtain ⟨b|⟨l,c⟩,rfl⟩ := r.e.surjective j
  case inr => exact (hne (r.pair_unique ho li l c _ e.symm).symm).elim
  cases a <;> cases b <;> simp_all

theorem vertex (t : Circle) (ht : t^n=1) (e : t^2 * (r.base false * r.base true) = 1)
    (i : Fin k) (z c : Plane) (h : f i c = 0) (hv : coords (f i z)^n = 1) :
    (r.align i:ℂ)^n * (axis t (f (r.e (.inl false)) z) -
      axis t (f (r.e (.inl false)) c))^n = 1 := by
  have he := r.aligned t e i z c
  rw [h,axis_zero,sub_zero] at he
  have q : axis t (f i z)^n = 1 := by
    rw [axis_apply,mul_pow,hv,← Circle.coe_pow,ht,Circle.coe_one,one_mul]
  rw [he,oriented] at q
  rw [← mul_pow]
  split at q
  · rw [← map_pow] at q
    exact (starRingEnd ℂ).injective (q.trans (map_one _).symm)
  exact q

theorem mirror (h : Dissects (OddFour.polygon n) P f)
    (hn : 5≤n) (hk : 2≤k) (ho : Odd n) (li : LinearIndependent ℚ (r.turns s))
    (t : Circle) (ht : t^n=1) (e : t^2 * (r.base false * r.base true) = 1) :
    ∀ x, axis t (f (r.e (.inl true)) x) = conj (axis t (f (r.e (.inl false)) x)) := by
  obtain ⟨i,j,hij,c,z,hic,hjc,hiz,hjz⟩ := meeting h hn hk
  have a := r.vertex t ht e i z c hic hiz
  have b := r.vertex t ht e j z c hjc hjz
  have eq : (r.align i)^n = (r.align j)^n := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow]
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one a) (a.trans b.symm)
  have hc : f (r.e (.inl false)) c = 0 ∧ f (r.e (.inl true)) c = 0 := by
    rcases r.locate ho li i j hij eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hic,hjc⟩
    exact ⟨hjc,hic⟩
  intro x
  have h' := r.aligned t e (r.e (.inl true)) x c
  rw [hc.1,hc.2,r.align_first,r.first] at h'
  rw [axis_zero,sub_zero,sub_zero,Circle.coe_one,one_mul] at h'
  exact h'

#print axioms locate
#print axioms mirror
end RegularDissection.EvenAngles.Placement.Grouping
