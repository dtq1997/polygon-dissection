import C2Actual

/-! [Codex] Within the active strip d_B < S ≤ h_A. One column is
enumerated in its auxiliary direction. The radius order, margin and
clock are tested on that same column, including arbitrary old successes.
The final start and the multiplicities of the three parts are outputs. -/
namespace UniformGCD.C2Column
open C2Actual

def passes {R : Type} (le : R → R → Prop) (r : Nat → R) (C : R)
    (inside : R → Nat → Prop) (m J : Nat) (base old : Nat → Nat) (i : Nat) : Prop :=
  le (r i) C ∧ inside (r i) (J + m * base i + old i)

theorem advance {m : Nat} (base old : Nat → Nat)
    (bounded : ∀ i, old i < m)
    (grow : ∀ i, base i ≤ base (i+1))
    (rise : ∀ i, old (i+1) < old i → base i < base (i+1)) (i : Nat) :
    m * base i + old i ≤ m * base (i+1) + old (i+1) := by
  by_cases drop : old (i+1) < old i
  · have k := Nat.mul_le_mul_left m (show base i + 1 ≤ base (i+1) from rise i drop)
    rw [Nat.mul_succ] at k
    have h := bounded i
    omega
  have k := Nat.mul_le_mul_left m (grow i)
  omega

/-- The first pass predicate on a fixed S level determines both the
    physical packet roles and the untouched part. No start is supplied. -/
theorem actual {R : Type} (le : R → R → Prop) (r : Nat → R) (C : R)
    (inside : R → Nat → Prop) (m J k N : Nat) (base old : Nat → Nat)
    (hm : 0 < m)
    (cap : ∀ i, le (r (i+1)) C → le (r i) C)
    (front : ∀ i a b, le (r (i+1)) C → a ≤ b →
      inside (r (i+1)) b → inside (r i) a)
    (bounded : ∀ i, old i < m)
    (grow : ∀ i, base i ≤ base (i+1))
    (rise : ∀ i, old (i+1) < old i → base i < base (i+1))
    (exit : ¬le (r N) C)
    (runway : ∀ t, t < m*k → le (r t) C ∧ base t = 0 ∧ old t = 0 ∧ inside (r t) J) :
    let P := passes le r C inside m J base old
    ∃ start, start + m*k ≤ N ∧
      (∀ t, P t ↔ t < start + m*k) ∧
      (∀ t, P (t+m*k) ↔ t < start) ∧
      (∀ t, (P t ∧ ¬ P (t+m*k)) ↔
        ∃ a b, a < k ∧ b < m ∧ t = start + (m*a+b) ∧
        ∀ i j, i < k → j < m → t = start + (m*i+j) → i = a ∧ j = b) := by
  intro P
  have back : ∀ i, P (i+1) → P i := by
    intro i hi
    exact ⟨cap i hi.1, front i (J + m * base i + old i) (J + m * base (i+1) + old (i+1)) hi.1
      (by have u := advance base old bounded grow rise i; omega) hi.2⟩
  have room : ∀ t, t < m*k → P t := by
    intro t ht
    obtain ⟨a,b,c,d⟩ := runway t ht
    exact ⟨a, by simpa [b,c] using d⟩
  have stop : ¬P N := fun h => exit h.1
  obtain ⟨s,h1,h2,h3⟩ := actual_packets P back N m k hm stop room
  refine ⟨s,h1,?_,h2,h3⟩
  intro t
  by_cases h : t < m*k
  · exact iff_of_true (room t h) (by omega)
  have e := h2 (t-m*k)
  rw [show t-m*k+m*k=t by omega] at e
  exact e.trans (by omega)

/-- A pre-existing run starting at j is booked once. The two remaining
    intervals give exact packets even for zero old successes. -/
theorem first_run (m q e j : Nat) (hm : 0 < m) (hj : j ≤ q) (t : Nat) :
    (t < m*q+e ↔
      t < m*j ∨ (m*j ≤ t ∧ t < m*j+e) ∨
      (m*j+e ≤ t ∧ t < m*j+e+m*(q-j))) ∧
    (t < m*j → t/m < j ∧ t%m < m ∧ m*(t/m)+t%m=t) ∧
    (m*j+e ≤ t → t < m*q+e →
      (t-(m*j+e))/m < q-j ∧ (t-(m*j+e))%m < m ∧
      m*j+e + (m*((t-(m*j+e))/m)+(t-(m*j+e))%m) = t) := by
  have a := Nat.mul_le_mul_left m hj
  rw [Nat.mul_sub]
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    obtain ⟨x,y,z,_⟩ := chunks hm h
    exact ⟨x,y,z⟩
  · intro h k
    have small : t-(m*j+e) < m*(q-j) := by rw [Nat.mul_sub]; omega
    obtain ⟨x,y,z,_⟩ := chunks hm small
    exact ⟨x,y,by omega⟩

end UniformGCD.C2Column
#print axioms UniformGCD.C2Column.actual
#print axioms UniformGCD.C2Column.first_run
