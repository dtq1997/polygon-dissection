import C2Column

/-! [Codex] Use a finite piece of a periodic orbit. No comparison across
the next turn is made. The buffer is needed only to identify physical hits. -/
namespace UniformGCD.C2Column

theorem finite_packets (m J k N : Nat) (base old : Nat → Nat)
    (inside : Nat → Nat → Prop) (hm : 0 < m)
    (front : ∀ i, i+1 < N → ∀ a b, a ≤ b → inside (i+1) b → inside i a)
    (out : ∀ i, N ≤ i → i < N+m*k → ∀ b, ¬ inside i b)
    (bounded : ∀ i, i < N → old i < m)
    (grow : ∀ i, i+1 < N → base i ≤ base (i+1))
    (rise : ∀ i, i+1 < N → old (i+1) < old i → base i < base (i+1))
    (space : m*k ≤ N)
    (runway : ∀ t, t < m*k → base t = 0 ∧ old t = 0 ∧ inside t J) :
    let P := fun t => inside t (J + m * base t + old t)
    ∃ start, start + m*k ≤ N ∧
      (∀ t, t < N → (P t ↔ t < start+m*k)) ∧
      (∀ t, t < N → (P (t+m*k) ↔ t < start)) ∧
      (∀ t, t < N → ((P t ∧ ¬ P (t+m*k)) ↔
        ∃ a b, a < k ∧ b < m ∧ t = start + (m*a+b) ∧
        ∀ i j, i < k → j < m → t = start + (m*i+j) → i = a ∧ j = b)) := by
  intro P
  let V := fun t => t < N ∧ P t
  have back : ∀ i, V (i+1) → V i := by
    rintro i ⟨hi,p⟩
    have hn : i < N := by omega
    refine ⟨hn,front i hi _ _ ?_ p⟩
    by_cases h : old (i+1) < old i
    · have e := Nat.mul_le_mul_left m (show base i+1 ≤ base (i+1) from rise i hi h)
      rw [Nat.mul_succ] at e
      have b := bounded i hn
      omega
    have e := Nat.mul_le_mul_left m (grow i hi)
    omega
  have room : ∀ t, t < m*k → V t := by
    intro t ht
    obtain ⟨a,b,c⟩ := runway t ht
    exact ⟨Nat.lt_of_lt_of_le ht space,by simpa [P,a,b] using c⟩
  obtain ⟨s,e,cut,slots⟩ := C2Actual.actual_packets V back N m k hm
    (fun h => Nat.lt_irrefl _ h.1) room
  have same (i : Nat) (hi : i < N+m*k) : V i ↔ P i := by
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    exact Nat.lt_of_not_ge fun h => out i h hi _ p
  refine ⟨s,e,?_,?_,?_⟩
  · intro t ht
    rw [← same t (by omega)]
    by_cases h : t < m*k
    · exact iff_of_true (room t h) (by omega)
    have w := cut (t-m*k)
    rw [show t-m*k+m*k=t by omega] at w
    exact w.trans (by omega)
  · intro t ht
    exact (same _ (by omega : t+m*k < N+m*k)).symm.trans (cut t)
  · intro t ht
    rw [← same t (by omega),← same (t+m*k) (by omega)]
    exact slots t
end UniformGCD.C2Column
#print axioms UniformGCD.C2Column.finite_packets
