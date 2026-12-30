import Init
/-! [Codex] C=3. A single accepted address at a time. In role-zero coordinates
    back i k l x is x + Δ(i,l) − Δ(i,k). No assumption that the same
    physical partners remain together at different steps. -/
namespace UniformGCD.C3Prefix
variable {R X : Type} (back : Nat → R → R → X → X)

def done (U : R → X → Prop) : Nat → R → X → Prop
  | 0, k, x => U k x
  | i+1, k, x => ∀ l, done U i l (back i k l x)

def readEnd (U : R → X → Prop) : List R → R → X → Prop
  | [], k, x => U k x
  | l :: w, k, x => readEnd U w l (back w.length k l x)

/-- The quantifier is over words of exactly the prescribed length, not
    arbitrary unselected ordinary edges elsewhere in the hypergraph. -/
theorem expand (U : R → X → Prop) (i : Nat) (k : R) (x : X) :
    done back U i k x ↔ ∀ w : List R, w.length = i → readEnd back U w k x := by
  induction i generalizing k x with
  | zero =>
    constructor
    · intro h w hw
      cases w with
      | nil => exact h
      | cons => simp at hw
    · intro h; exact h [] rfl
  | succ i ih =>
    constructor
    · intro h w hw
      cases w with
      | nil => simp at hw
      | cons l w =>
        have e : w.length = i := Nat.succ.inj hw
        rw [readEnd, e]
        exact (ih _ _).mp (h l) w e
    · intro h l
      apply (ih _ _).mpr
      intro w hw
      have a := h (l :: w) (by simp [hw])
      rwa [readEnd,hw] at a

theorem prefix_closed (self : ∀ i k x, back i k k x = x)
    (U : R → X → Prop) {i : Nat} {k : R} {x : X}
    (h : done back U (i+1) k x) : done back U i k x := by
  have a := h k
  rwa [self] at a

/-- Failure under a tighter real test has a witness with the entire original
    test still true. This also applies when the tests contain multiple roles. -/
theorem witness (U G : R → X → Prop) (i : Nat) (k : R) (x : X)
    (ok : done back U i k x)
    (fail : ¬ done back (fun j z => U j z ∧ G j z) i k x) :
    ∃ w : List R, w.length = i ∧ readEnd back U w k x ∧ ¬readEnd back G w k x := by
  induction i generalizing k x with
  | zero => exact ⟨[], rfl, ok, fun h => fail ⟨ok,h⟩⟩
  | succ i ih =>
    apply Classical.byContradiction
    intro none
    apply fail
    intro l
    apply Classical.byContradiction
    intro nf
    obtain ⟨w, hw, hu, hg⟩ := ih _ _ (ok l) nf
    apply none
    exact ⟨l :: w, by simp [hw], by rw [readEnd, hw]; exact hu,
      by rw [readEnd, hw]; exact hg⟩

/-- Bound the entire failing chain by summing one-step bounds in an ordered
    additive scale. This does not assume the terminal bad point is near x. -/
theorem near_failure {D : Type} [LE D] (dist : X → X → D)
    (rad : Nat → D) (step : D)
    (base : ∀ y, dist y y ≤ rad 0)
    (tri : ∀ i x y z, dist x y ≤ step → dist y z ≤ rad i → dist x z ≤ rad (i+1))
    (small : ∀ i k l x, dist x (back i k l x) ≤ step)
    (U : X → Prop) (i : Nat) (k : R) (x : X)
    (fail : ¬done back (fun _ => U) i k x) :
    ∃ z, ¬ U z ∧ dist x z ≤ rad i := by
  induction i generalizing k x with
  | zero => exact ⟨x, fail, base x⟩
  | succ i ih =>
    apply Classical.byContradiction
    intro none
    apply fail
    intro l
    apply Classical.byContradiction
    intro nf
    obtain ⟨z, hz, close⟩ := ih _ _ nf
    exact none ⟨z, hz, tri i _ _ _ (small i k l x) close⟩

/-- Ordinary activation excludes all of S, on every role. -/
def held (input clean complete special : Prop) (b : Nat) : Prop :=
  input ∧ clean ∧ complete ∧ ¬special ∧ b = 1

def active (input clean complete special : Prop) (b : Nat) : Prop :=
  ¬special ∧ 0 < b ∧ ¬held input clean complete special b

theorem no_return (input clean complete special : Prop) (b : Nat)
    (h : held input clean complete special b) : ¬active input clean complete special b :=
  fun a => a.2.2 h

open scoped Classical

/-- Count the actually successful steps of the frozen match. -/
noncomputable def paid (U : X → Prop) (k : R) (x : X) : Nat → Nat
  | 0 => 0
  | i+1 => if done back (fun _ => U) (i+1) k x then i+1 else paid U k x i

theorem paid_le (U : X → Prop) (k : R) (x : X) (b : Nat) :
    paid back U k x b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [paid]; split <;> omega

theorem paid_of_done (U : X → Prop) (k : R) (x : X) (b : Nat)
    (h : done back (fun _ => U) b k x) : paid back U k x b = b := by
  cases b with
  | zero => rfl
  | succ i => simp only [paid, h, ite_true]

/-- `length` is the actual length less the number already paid at entrance.
    For a matched actual request, a full role word must leave its own set. -/
theorem late_split (U : X → Prop) (k : R) (x : X) (length m : Nat)
    (need : 0 < (length - paid back U k x (length % m)) % m) :
    ¬U x ∨ (U x ∧ ∃ w : List R, w.length = length % m ∧
      ¬readEnd back (fun _ => U) w k x) := by
  by_cases hx : U x
  · refine .inr ⟨hx, ?_⟩
    apply Classical.byContradiction
    intro none
    have h : done back (fun _ => U) (length % m) k x := by
      apply (expand back _ _ _ _).mpr
      intro w hw
      exact Classical.byContradiction (fun hn => none ⟨w, hw, hn⟩)
    have e : length - length % m = m * (length / m) := by
      have := Nat.mod_add_div length m
      omega
    rw [paid_of_done back U k x _ h, e, Nat.mul_mod_right] at need
    exact Nat.lt_irrefl 0 need
  · exact .inl hx

/-- The full initial universe is used. A partner ticket is a request with
    its nonzero role. The image map is the actual frozen joint selection. -/
theorem unused {I : Type} (f : I → X) (S : X → Prop) (special cancel : I → Prop)
    (legal : ∀ i, S (f i)) (unique : ∀ i j, f i = f j → i = j)
    (onlySpecial : ∀ i, cancel i → special i) (x : X) :
    (S x ∧ ¬∃ i, ¬cancel i ∧ f i = x) ↔
    (S x ∧ ¬((∃ i, special i ∧ f i = x) ∨ (∃ i, ¬special i ∧ f i = x))) ∨
      (∃ i, special i ∧ cancel i ∧ f i = x) := by
  constructor
  · intro h
    by_cases used : ∃ i, f i = x
    · obtain ⟨i, hi⟩ := used
      have hc : cancel i := Classical.byContradiction fun a => h.2 ⟨i,a,hi⟩
      exact .inr ⟨i,onlySpecial i hc,hc,hi⟩
    · refine .inl ⟨h.1, ?_⟩
      intro hit
      cases hit with
      | inl he => obtain ⟨i,_,e⟩ := he; exact used ⟨i,e⟩
      | inr he => obtain ⟨i,_,e⟩ := he; exact used ⟨i,e⟩
  · intro h
    cases h with
    | inl empty =>
      refine ⟨empty.1, ?_⟩
      intro hit
      obtain ⟨i,_,hi⟩ := hit
      by_cases hs : special i
      · exact empty.2 (.inl ⟨i,hs,hi⟩)
      · exact empty.2 (.inr ⟨i,hs,hi⟩)
    | inr rel =>
      obtain ⟨i,_,hc,hi⟩ := rel
      refine ⟨hi ▸ legal i, ?_⟩
      intro hit
      obtain ⟨j,hj,ej⟩ := hit
      exact hj (unique i j (hi.trans ej.symm) ▸ hc)
end UniformGCD.C3Prefix
#print axioms UniformGCD.C3Prefix.expand
#print axioms UniformGCD.C3Prefix.prefix_closed
#print axioms UniformGCD.C3Prefix.witness
#print axioms UniformGCD.C3Prefix.near_failure
#print axioms UniformGCD.C3Prefix.no_return
#print axioms UniformGCD.C3Prefix.unused
#print axioms UniformGCD.C3Prefix.paid_le
#print axioms UniformGCD.C3Prefix.late_split

/-! The actual simultaneous packets for all fixed addresses.  `toRep a k`
    is B_k on address a.  `move` and `undo` translate in role-zero coordinates
    by Δ and -Δ.  No disjointness is assumed after the initial matching. -/
namespace UniformGCD.C3Prefix.Execution
variable {A R X Y : Type} (U : A → X → Prop) (b : A → Nat)
  (toRep : A → R → X → Y) (move undo : A → Nat → R → X → X)

def pull (a : A) (i : Nat) (k l : R) (x : X) := move a i l (undo a i k x)

def success (a : A) (i : Nat) (k : R) (x : X) : Prop :=
  done (pull move undo a) (fun _ => U a) i k x

/-- At stage i, construct the single common parameter set P_i. -/
def packet (a : A) (i : Nat) (p : X) : Prop :=
  i < b a ∧ ∀ l, success U move undo a i l (move a i l p)

/-- What was actually visited, not an a priori role test. -/
def visited (i : Nat) (y : Y) : Prop :=
  ∃ a k p, packet U b move undo a i p ∧ toRep a k (move a i k p) = y

variable (rightInv : ∀ a i k x, move a i k (undo a i k x) = x)
  (leftInv : ∀ a i k p, undo a i k (move a i k p) = p)
  (initial : ∀ a k x a' k' x', U a x → U a' x' →
    toRep a k x = toRep a' k' x' → a = a' ∧ k = k' ∧ x = x')

include rightInv in
theorem stays {a : A} {i : Nat} {k : R} {x : X}
    (h : success U move undo a i k x) : U a x := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact ih (prefix_closed (pull move undo a) (fun j l t => rightInv a j l t)
      (fun _ => U a) h)

include rightInv leftInv initial in
theorem unique_packet {a a' : A} {i : Nat} {k k' : R} {p p' : X}
    (ha : packet U b move undo a i p) (hb : packet U b move undo a' i p')
    (eq : toRep a k (move a i k p) = toRep a' k' (move a' i k' p')) :
    a = a' ∧ k = k' ∧ p = p' := by
  obtain ⟨rfl,rfl,e⟩ := initial _ _ _ _ _ _
    (stays U move undo rightInv (ha.2 k)) (stays U move undo rightInv (hb.2 k')) eq
  have f := congrArg (undo a i k) e
  rw [leftInv, leftInv] at f
  exact ⟨rfl,rfl,f⟩

include rightInv leftInv initial in
theorem exact_stage (a : A) (k : R) (x : X) (hx : U a x) (i : Nat) :
    visited U b toRep move undo i (toRep a k x) ↔
      i < b a ∧ success U move undo a (i+1) k x := by
  constructor
  · rintro ⟨a', k', p, h, he⟩
    obtain ⟨rfl,rfl,rfl⟩ := initial a k x a' k' _ hx
      (stays U move undo rightInv (h.2 k')) he.symm
    refine ⟨h.1, ?_⟩
    intro l
    change success U move undo a i l (move a i l (undo a i k (move a i k p)))
    rw [leftInv]
    exact h.2 l
  · rintro ⟨hi,hs⟩
    refine ⟨a,k,undo a i k x, ⟨hi, fun l => hs l⟩, ?_⟩
    rw [rightInv]

include rightInv in
theorem never_visited (S : Y → Prop)
    (reserved : ∀ a k x, U a x → ¬ S (toRep a k x))
    (i : Nat) (y : Y) (hy : S y) : ¬visited U b toRep move undo i y := by
  rintro ⟨a,k,p,h,rfl⟩
  exact reserved a k _ (stays U move undo rightInv (h.2 k)) hy

include rightInv leftInv initial in
theorem previous_stage {i : Nat} {y : Y}
    (hit : visited U b toRep move undo (i+1) y) :
    visited U b toRep move undo i y := by
  obtain ⟨a,k,p,h,rfl⟩ := hit
  have hs := h.2 k
  have hu := stays U move undo rightInv hs
  exact (exact_stage U b toRep move undo rightInv leftInv initial a k _ hu i).mpr
    ⟨Nat.lt_of_succ_lt h.1, hs⟩
open scoped Classical

/-- Count actual visits by addition; there is at most one packet per stage. -/
noncomputable def count (y : Y) : Nat → Nat
  | 0 => 0
  | i+1 => count y i + if visited U b toRep move undo i y then 1 else 0

include rightInv leftInv initial in
theorem count_eq (a : A) (k : R) (x : X) (hx : U a x) (j : Nat) (hj : j ≤ b a) :
    count U b toRep move undo (toRep a k x) j = paid (pull move undo a) (U a) k x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [count, ih (by omega), paid]
    have v := exact_stage U b toRep move undo rightInv leftInv initial a k x hx j
    by_cases h : done (pull move undo a) (fun _ => U a) (j+1) k x
    · have old := prefix_closed (pull move undo a) (fun i l t => rightInv a i l t)
        (fun _ => U a) h
      rw [ite_eq_left (v.mpr ⟨hj,h⟩), ite_eq_left h, paid_of_done _ _ _ _ j old]
    · rw [ite_eq_right (fun hv => h (v.mp hv).2), ite_eq_right h, Nat.add_zero]

include rightInv leftInv initial in
theorem actual_failure (a : A) (k : R) (x : X) (hx : U a x) (length m : Nat)
    (hb : b a = length % m)
    (need : 0 < (length - count U b toRep move undo (toRep a k x) (b a)) % m) :
    ∃ w : List R, w.length = b a ∧
      ¬readEnd (pull move undo a) (fun _ => U a) w k x := by
  rw [count_eq U b toRep move undo rightInv leftInv initial a k x hx _ (Nat.le_refl _),hb] at need
  rw [hb]
  exact ((late_split (pull move undo a) (U a) k x length m need).resolve_left
    (fun hn => hn hx)).2
end UniformGCD.C3Prefix.Execution
#print axioms UniformGCD.C3Prefix.Execution.count_eq
#print axioms UniformGCD.C3Prefix.Execution.actual_failure
#print axioms UniformGCD.C3Prefix.Execution.unique_packet
#print axioms UniformGCD.C3Prefix.Execution.exact_stage
#print axioms UniformGCD.C3Prefix.Execution.never_visited
#print axioms UniformGCD.C3Prefix.Execution.previous_stage
