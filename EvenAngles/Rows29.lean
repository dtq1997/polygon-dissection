import EvenAngles.Boundary29

/- For each chosen edge and each view, evaluate the boundary equation
   twice. The second power retains exactly the first translation term.
   Cf. Libra's Hepta/BoundaryMoments.lean, generalized here to arbitrary
   indices and both orientations. See LICENSE-Libra and NOTICE-Libra. -/
noncomputable section
namespace RegThree.Boundary
open Complex Function
open scoped ComplexConjugate

variable {ι : Type*} {n : ℕ} {P : Set ℂ} {b : ι → Bool} {u : ι → Circle} {t : ι → ℂ}

def value (n j m : ℕ) (P : Set ℂ) (v : View) := M m (ends n j P v)

theorem finite_value (hp : Region P) (hn : 5 ≤ n) (j m : ℕ) :
    HasFiniteSupport (value n j m P) :=
  (hp.finite_views (rayDir_ne hn j)).comp (g:=M m) (map_zero _)

def indicator (n : ℕ) (y : Circle) : ℂ := weight (hit n y 0)

theorem indicator_eq (n : ℕ) (y : Circle) :
    indicator n y = if (y:ℂ)^n = 1 then 1 else 0 := by
  unfold indicator hit
  split <;> simp

theorem indicator_count (hn : 0<n) :
    HasFiniteSupport (indicator n) ∧ ∑ᶠ y, indicator n y = n := by
  obtain ⟨hf,e⟩ := hit_count hn (root_primitive hn) (fun _ => 0)
  refine ⟨hf.comp (g:=fun z : ℤ => (z:ℂ)) (by simp),?_⟩
  simpa [indicator,e] using (map_finsum (Int.castRingHom ℂ) hf).symm

def outer (n j m : ℕ) (y : Circle) :=
  ((root n ^ (j+1))^m - (root n ^ j)^m) *
    (indicator n y + (-1:ℂ)^m * indicator n (-y))

theorem value_sum [Fintype ι] (L : Model n P b u t) (hn : 5 ≤ n)
    (j m : ℕ) (v : View) :
    (∑ i, M m (X (vect v (t i)) * ends n j P (follow (b i) (u i) v))) =
      outer n j m v.2 := by
  have e (a : Mass) (y : Circle) : M m (a * hit n y 0) = M m a * indicator n y := by
    unfold indicator hit
    split <;> simp
  have h := congrArg (M m) (equation L hn j v)
  rw [map_sum,map_add,e,← Circle.coe_neg,e,edge,opp,map_sub,map_sub,M_X,M_X,M_X,M_X,neg_pow,neg_pow] at h
  rw [h,outer]
  ring

theorem first [Fintype ι] (L : Model n P b u t) (hn : 5 ≤ n) (j : ℕ) (v : View) :
    (∑ i, value n j 1 P (follow (b i) (u i) v)) = outer n j 1 v.2 := by
  rw [← value_sum L hn]
  exact Finset.sum_congr rfl (fun _ _ => (M_one_move (M_tips_zero
    (L.shape.viewed _) (rayDir_ne hn _)) _).symm)

theorem second [Fintype ι] (L : Model n P b u t) (hn : 5 ≤ n) (j : ℕ) (v : View) :
    (∑ i, (value n j 2 P (follow (b i) (u i) v) +
      2 * vect v (t i) * value n j 1 P (follow (b i) (u i) v))) = outer n j 2 v.2 := by
  rw [← value_sum L hn]
  exact Finset.sum_congr rfl (fun _ _ => (M_two_move (M_tips_zero
    (L.shape.viewed _) (rayDir_ne hn _)) _).symm)

#print axioms first
#print axioms second
end RegThree.Boundary
