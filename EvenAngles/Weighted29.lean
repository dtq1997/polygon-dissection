import EvenAngles.Transform29

/- Apply the same sum to both views. The outer first moment and second
   moment are kept separate until the translation term vanishes. -/
noncomputable section
namespace RegularDissection.EvenAngles.Series.Scale
open RegThree RegThree.Boundary Function
open scoped ComplexConjugate
variable {ι : Type*} {n : ℕ} {P : Set ℂ} {b : ι → Bool} {u : ι → Circle} {t : ι → ℂ}

def sense (c a : Bool) := if c then !a else a
def unit (c : Bool) (z : Circle) := if c then z⁻¹ else z
def offset (c : Bool) (t : ℂ) := if c then conj t else t

theorem follow_eq (a c : Bool) (z y : Circle) :
    follow a z (c,y) = (sense c a,y * unit c z) := by
  cases a <;> cases c <;> simp [follow,sense,unit,Equiv.prodShear]

def col (n m : ℕ) (P : Set ℂ) (c : Bool) (y : Circle) := value n 0 m P (c,y)

theorem col_finite (hp : Region P) (hn : 5 ≤ n) (m : ℕ) (c : Bool) (z : Circle) :
    HasFiniteSupport (fun y => col n m P c (y*z)) := by
  apply HasFiniteSupport.comp_of_injective (g:=fun y => (c,y*z))
    (f:=value n 0 m P) _ (finite_value hp hn 0 m)
  intro y y' h
  exact mul_right_cancel (congrArg Prod.snd h)

variable (s : Scale)
def W (n r : ℕ) (P : Set ℂ) (c : Bool) := s.T r (col n 1 P c)
def E (n : ℕ) (P : Set ℂ) (c : Bool) := s.T 0 (col n 2 P c)

theorem weighted_first [Fintype ι] (L : Model n P b u t) (hn : 5≤n) (r : ℕ) (c : Bool) :
    (∑ i, s.wave r (unit c (u i)) * s.W n r P (sense c (b i))) = s.T r (outer n 0 1) := by
  let F (i : ι) (y : Circle) := col n 1 P (sense c (b i)) (y*unit c (u i))
  have h : (fun y => ∑ i, F i y) = outer n 0 1 := by
    funext y
    simpa only [F,col,follow_eq] using first L hn 0 (c,y)
  rw [← h,T_sum _ _ (fun _ => col_finite L.shape hn _ _ _)]
  exact Finset.sum_congr rfl fun i _ => (s.T_shift r (unit c (u i)) _).symm

theorem weighted_second [Fintype ι] (L : Model n P b u t) (hn : 5≤n)
    (zero : ∀ a, s.W n 1 P a = 0) (c : Bool) :
    (∑ i, s.wave 0 (unit c (u i)) * s.E n P (sense c (b i))) = s.T 0 (outer n 0 2) := by
  let F (i : ι) (m : ℕ) (y : Circle) := col n m P (sense c (b i)) (y*unit c (u i))
  let G (i : ι) (y : Circle) := (2*offset c (t i)) * (y * F i 1 y)
  have hf (i : ι) (m : ℕ) : HasFiniteSupport (F i m) := col_finite L.shape hn _ _ _
  have hg (i : ι) : HasFiniteSupport (G i) :=
    ((hf i 1).fun_mul_right (fun y : Circle => (y:ℂ))).fun_mul_right (fun _ => 2 * offset c (t i))
  have h : (fun y => ∑ i, (F i 2 y + G i y)) = outer n 0 2 := by
    funext y
    rw [← second L hn 0 (c,y)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [follow_eq,vect,F,G,col,offset]
    ring
  rw [← h,T_sum _ _ (fun i => (hf i 2).fun_add (hg i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [T_add _ _ (hf i 2) (hg i)]
  have z : s.T 0 (G i) = 0 := by
    unfold G
    rw [T_scalar,T_translation]
    unfold F
    rw [T_shift,show s.T 1 (col n 1 P (sense c (b i))) = 0 from zero _,mul_zero,mul_zero]
  rw [z,add_zero]
  exact (s.T_shift 0 (unit c (u i)) _).symm

#print axioms weighted_first
#print axioms weighted_second
end RegularDissection.EvenAngles.Series.Scale
