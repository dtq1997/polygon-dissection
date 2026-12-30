import C2FiniteColumn

/-! The search for the first failure may extend outside the polygon.
The first group can charge only a site of the original domain. The second
groups, and the remaining interval, lie in the domain without a new test. -/

namespace UniformGCD.C2Column

open Classical

/-- Each slot has at most one packet number and one role. -/
def slots (m j k t : Nat) : Prop :=
  ∃ a b, a < k ∧ b < m ∧ t = j + (m*a+b) ∧
    ∀ c d, c < k → d < m → t = j + (m*c+d) → c = a ∧ d = b

theorem slots_iff (m j k t : Nat) (hm : 0 < m) :
    slots m j k t ↔ j ≤ t ∧ t < j+m*k := by
  constructor
  · rintro ⟨a,b,hk,hb,e,_⟩
    have h := Nat.mul_le_mul_left m (show a+1 ≤ k from hk)
    rw [Nat.mul_succ] at h
    omega
  rintro ⟨lo,hi⟩
  obtain ⟨a,b,c,un⟩ := C2Actual.chunks (k:=k) (j:=t-j) hm (by omega)
  refine ⟨_,_,a,b,by omega,?_⟩
  exact fun i l _ hl h => un i l hl (by omega)

noncomputable def count (p : Prop) : Nat := if p then 1 else 0

/-- A given old run is counted only once even if it crosses the
    boundary between the two radial ranges. Positions outside the
    original domain, including the search buffer, carry mass zero. -/
theorem restricted (m J k N : Nat) (base old : Nat → Nat)
    (inside : Nat → Nat → Prop) (hm : 0 < m)
    (front : ∀ i, i+1 < N → ∀ a b, a ≤ b → inside (i+1) b → inside i a)
    (out : ∀ i, N ≤ i → i < N+m*k → ∀ b, ¬ inside i b)
    (bounded : ∀ i, i < N → old i < m)
    (grow : ∀ i, i+1 < N → base i ≤ base (i+1))
    (rise : ∀ i, i+1 < N → old (i+1) < old i → base i < base (i+1))
    (space : m*k ≤ N)
    (runway : ∀ t, t < m*k → base t = 0 ∧ old t = 0 ∧ inside t J)
    (domain : Nat → Prop)
    (support : ∀ i < N, ∀ b, inside i b → domain i) :
    let P := fun t => inside t (J + m * base t + old t)
    ∃ s, s+m*k ≤ N ∧
      (∀ i < N, (slots m s k i ∨ P (i+m*k)) → domain i) ∧
      ∀ i < N, ∀ d j t : Nat, J + m * base i = m*d → j ≤ d →
      (domain i → (P i ↔ J + m * base i + old i ≤ t)) →
        count (domain i ∧ slots m 0 j t) +
        count (domain i ∧ m*j ≤ t ∧ t < m*j + old i) +
        count (domain i ∧ slots m (m*j + old i) (d-j) t) +
        count (slots m s k i) + count (P (i+m*k)) = count (domain i) := by
  intro P
  obtain ⟨s,hs,first,last,_⟩ :=
    finite_packets m J k N base old inside hm front out bounded grow rise space runway
  have inD : ∀ i < N, (slots m s k i ∨ P (i+m*k)) → domain i := by
    intro i hi v
    have l : P (i+m*k) ↔ i < s := last i hi
    rw [slots_iff _ _ _ _ hm, l] at v
    exact support i hi _ ((first i hi).mpr (by omega))
  refine ⟨s,hs,inD,?_⟩
  intro i hi d j t hd hj age
  rw [hd] at age
  by_cases h : domain i
  · have cut := (age h).symm.trans (first i hi)
    have l : P (i+m*k) ↔ i < s := last i hi
    rw [slots_iff _ _ _ _ hm, slots_iff _ _ _ _ hm, slots_iff _ _ _ _ hm]
    simp only [h,true_and,l,Nat.zero_add,Nat.mul_sub,count]
    have b := Nat.mul_le_mul_left m hj
    rw [ite_eq_left trivial]
    split <;> split <;> split <;> split <;> split <;> omega
  · have a : ¬ slots m s k i := fun v => h (inD i hi (.inl v))
    have b : ¬ P (i+m*k) := fun v => h (inD i hi (.inr v))
    simp [count,h,a,b]

end UniformGCD.C2Column

#print axioms UniformGCD.C2Column.slots_iff
#print axioms UniformGCD.C2Column.restricted
