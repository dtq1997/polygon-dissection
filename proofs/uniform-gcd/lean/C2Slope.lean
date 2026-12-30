import Init

/-! [Codex] Two possible slopes for the single-field construction.
Numbers are in units of 1/N. The bad rational may have either sign.
The second theorem quantifies over the entire cell, including all
later choices of the centre used to estimate the exact phase. -/
namespace UniformGCD.C2Slope

def clear (N K E x : Int) : Prop :=
  ∀ k : Int, 1 ≤ k → k ≤ K → ∀ p : Int,
    E < k*x - p*N ∨ k*x - p*N < -E

private theorem cross {N K E x k p l : Int}
    (he : 0 ≤ E) (hl : 1 ≤ l) (hu : l ≤ K)
    (lo : -E ≤ k*x - p*N) (hi : k*x - p*N ≤ E) :
    -(K*E) ≤ l*k*x - l*p*N ∧ l*k*x - l*p*N ≤ K*E := by
  have u := Int.mul_le_mul_of_nonneg_right hu he
  have v := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ l by omega)
  have w := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ l by omega)
  rw [Int.mul_neg, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at v
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at w
  omega

theorem two {N K E x y : Int} (he : 0 ≤ E)
    (far : K*E + K*E < y-x) (hk : 1 ≤ K)
    (near : K*K*(y-x) + K*E + K*E < N) :
    clear N K E x ∨ clear N K E y := by
  classical
  by_cases h : clear N K E x
  · exact .inl h
  right
  intro l hl hlu q
  apply Classical.byContradiction
  intro g
  apply h
  intro k h₁ h₂ p
  apply Classical.byContradiction
  intro f
  obtain ⟨hx,hx'⟩ := cross (N:=N) (x:=x) (p:=p) (k:=k) he hl hlu (by omega) (by omega)
  obtain ⟨hy,hy'⟩ := cross (N:=N) (x:=y) (p:=q) (k:=l) he h₁ h₂ (by omega) (by omega)
  rw [Int.mul_comm l k] at hx hx'
  have hke := Int.mul_nonneg (show 0 ≤ K by omega) he
  have hk1 := Int.mul_pos (show 0 < k by omega) (show 0 < l by omega)
  have hk2 : k*l ≤ K*K := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right h₂ (by omega : 0 ≤ l))
    (Int.mul_le_mul_of_nonneg_left hlu (by omega : 0 ≤ K))
  have hd := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ k*l)
    (by omega : 0 ≤ y-x)
  have hu := Int.mul_le_mul_of_nonneg_right hk2 (by omega : 0 ≤ y-x)
  rw [Int.one_mul, Int.mul_sub] at hd
  rw [Int.mul_sub] at hu
  have hn : 0 < N := by omega
  have pos : 0 < (k*q - l*p)*N := by rw [Int.sub_mul]; omega
  have lt : (k*q - l*p)*N < N := by rw [Int.sub_mul]; omega
  by_cases h0 : k*q - l*p ≤ 0
  · have h3 := Int.mul_le_mul_of_nonneg_right h0 (by omega : 0 ≤ N)
    rw [Int.zero_mul] at h3
    omega
  · have h3 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ k*q - l*p)
      (by omega : 0 ≤ N)
    rw [Int.one_mul] at h3
    omega

theorem cell {N K E H x y : Int} (he : 0 ≤ E) (hh : 0 ≤ H)
    (hk : 1 ≤ K)
    (far : K*(E+K*H) + K*(E+K*H) < y-x)
    (near : K*K*(y-x) + K*(E+K*H) + K*(E+K*H) < N) :
    ∃ z, (z = x ∨ z = y) ∧ ∀ t, z-H ≤ t → t ≤ z+H → clear N K E t := by
  have hb := Int.mul_nonneg (show 0 ≤ K by omega) hh
  have both := two (E:=E+K*H) (by omega) far hk near
  have go : ∀ z, clear N K (E+K*H) z → ∀ t, z-H ≤ t → t ≤ z+H → clear N K E t := by
    intro z h t lo hi k h1 h2 p
    have a := Int.mul_le_mul_of_nonneg_left (show t-z ≤ H by omega) (show 0 ≤ k by omega)
    have b := Int.mul_le_mul_of_nonneg_left (show z-t ≤ H by omega) (show 0 ≤ k by omega)
    have c := Int.mul_le_mul_of_nonneg_right h2 hh
    rw [Int.mul_sub] at a b
    have := h k h1 h2 p
    omega
  cases both with
  | inl h => exact ⟨x,.inl rfl,go x h⟩
  | inr h => exact ⟨y,.inr rfl,go y h⟩

end UniformGCD.C2Slope
#print axioms UniformGCD.C2Slope.two
#print axioms UniformGCD.C2Slope.cell
