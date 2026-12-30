import Init

/-! [Codex] The deterministic first clock in the lower region.
    Use signed fixed-point units 1/N. To lift to real data use
    floor(N * age) and ceil(N * drift). This does not perturb the test.
    The interesting part is that the drift integer can be enormous. -/
namespace UniformGCD.OneField

def up (d N : Int) := -((-d) / N)

theorem up_eq {q d N : Int} (h : 0 < N)
    (a : (q-1)*N < d) (b : d ≤ q*N) : up d N = q := by
  unfold up
  have lo : -q*N ≤ -d := by rw [Int.neg_mul]; omega
  have hi : -d < (-q+1)*N := by
    rw [show -q+1 = -(q-1) by omega, Int.neg_mul]; omega
  have h1 := (Int.le_ediv_iff_mul_le h).2 lo
  have h2 := (Int.ediv_lt_iff_lt_mul h).2 hi
  omega

def accepts (N m : Int) (a d : Int → Int) (j : Int) : Prop :=
  m * up (d j) N ≤ a j / N

theorem first (N m Z W E F : Int) (a d : Int → Int)
    (hn : 0 < N)
    (zlo : (up Z N-1)*N + E < Z) (zhi : Z + E ≤ up Z N*N)
    (wlo : (up W N-1)*N + F < W) (whi : W + F ≤ up W N*N)
    (age : ∀ j : Int, up Z N + m * up W N - 1 ≤ j → j ≤ up Z N + m * up W N →
         j*N - Z - E ≤ a j ∧ a j ≤ j*N - Z + E)
    (ramp : ∀ j : Int, up Z N + m * up W N - 1 ≤ j → j ≤ up Z N + m * up W N →
         W - F ≤ d j ∧ d j ≤ W + F) :
    let j := up Z N + m * up W N
    accepts N m a d j ∧ ¬ accepts N m a d (j-1) ∧ j % m = up Z N % m := by
  intro j
  have hu : ∀ i, j-1 ≤ i → i ≤ j → up (d i) N = up W N := by
    intro i lo hi
    obtain ⟨h₁,h₂⟩ := ramp i lo hi
    apply up_eq hn <;> omega
  have e₁ : j*N = up Z N*N + (m * up W N)*N := Int.add_mul _ _ _
  have e₂ : (j-1)*N = (up Z N-1)*N + (m * up W N)*N := by
    rw [show j-1 = (up Z N-1) + m * up W N by unfold j; omega, Int.add_mul]
  have hi := (age j (by omega) (by omega)).1
  have lo := (age (j-1) (by omega) (by omega)).2
  refine ⟨?_, ?_, ?_⟩
  · rw [accepts, hu _ (by omega) (by omega), Int.le_ediv_iff_mul_le hn]
    omega
  · rw [accepts, hu _ (by omega) (by omega), Int.le_ediv_iff_mul_le hn]
    omega
  · exact Int.add_mul_emod_self_left _ _ _

end UniformGCD.OneField
#print axioms UniformGCD.OneField.first


namespace UniformGCD.OneField

/-- The same integer cannot be approached twice. -/
theorem ordered_hits (N F : Int) (h : 0 < N)
    (w : Nat → Int) (rise : ∀ i, w i + 2*F < w (i+1)) (hf : 0 ≤ F)
    {i j : Nat} (lt : i < j) {u v : Int}
    (left : u*N - F ≤ w i) (right : w j ≤ v*N + F) : u < v := by
  have mono : ∀ a b, a ≤ b → w a ≤ w b := by
    intro a b hab
    induction hab with
    | refl => omega
    | @step b _ ih => change w a ≤ w (b+1); have := rise b; omega
  have hr := rise i
  have hl := mono (i+1) j lt
  by_cases hv : v ≤ u
  · have hb := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt h)
    omega
  · omega

/-- Price the actual finite list. Each integer may cost a whole sample. -/
theorem hits_price (N F : Int) (h : 0 < N) (hf : 0 ≤ F)
    (w : Nat → Int) (rise : ∀ i, w i + 2*F < w (i+1))
    (lo hi : Int) (hbox : lo ≤ hi)
    (bad : List Nat) (ordered : bad.Pairwise (· < ·))
    (near : ∀ i ∈ bad, ∃ u : Int, lo ≤ u ∧ u ≤ hi ∧
        u*N-F ≤ w i ∧ w i ≤ u*N+F) :
    (bad.length : Int) ≤ hi-lo+1 := by
  have stronger : ∀ (s : List Nat) (l : Int), l ≤ hi+1 →
      s.Pairwise (· < ·) →
      (∀ i ∈ s, ∃ u : Int, l ≤ u ∧ u ≤ hi ∧
        u*N-F ≤ w i ∧ w i ≤ u*N+F) → (s.length : Int) ≤ hi-l+1 := by
    intro s
    induction s with
    | nil => intro l h₁ _ _; simp; omega
    | cons i s ih =>
      intro l _ hs hn
      obtain ⟨u,ul,ub,ua,_⟩ := hn i (by simp)
      obtain ⟨hij,hs'⟩ := List.pairwise_cons.mp hs
      have hb := ih (u+1) (by omega) hs' (by
        intro j hj
        obtain ⟨v,_,vb,va,ve⟩ := hn j (by simp [hj])
        exact ⟨v,ordered_hits N F h w rise hf (hij _ hj) ua ve,vb,va,ve⟩)
      rw [List.length_cons]
      omega
  exact stronger bad lo (by omega) ordered near

/-- Without the integer margin on W, a downward jump can change the residue. -/
def falling (i : Int) : Int := if i ≤ 2 then 101 else 99
example : ¬ accepts 100 3 (fun i => 100*i + 175) falling 2 ∧
    accepts 100 3 (fun i => 100*i + 175) falling 3 ∧
    3 % 3 ≠ up 125 100 % 3 := by unfold accepts; decide

end UniformGCD.OneField
#print axioms UniformGCD.OneField.hits_price
