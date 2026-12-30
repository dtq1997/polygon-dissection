import Init

/-! [Codex] A parameter cell in a preinstalled fork. One shared stem,
many private tails. No hypothesis that two outgoing edges at an
installed vertex have to coincide. Slot weights are multiplicities
at a single arbitrary test point. The final member of a selected
group is put back on the private tail. -/

namespace UniformGCD.C2ForkChoice

def pay (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => a + pay b bs

def last (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => last b bs

theorem replace (a : Nat) (bs : List Nat) :
    pay a bs + last a bs = bs.sum + a := by
  induction bs generalizing a with
  | nil => simp [pay, last]
  | cons b bs ih =>
    simp only [pay, last, List.sum_cons]
    have := ih b
    omega

structure Tail where
  depart : Nat
  points : List Nat

def tip (a : Nat) (stem : List Nat) (b : Tail) :=
  last a (stem.take b.depart)

def old (stem : List Nat) (arms : List Tail) :=
  stem.sum + (arms.map (fun b => b.points.sum)).sum

/- Selected indices are by position, including when two branches have
identical images at the observation point. -/
def activate (a : Nat) (stem : List Nat) (arms : List Tail) (k : Nat) : Nat :=
  match arms[k]? with
  | none => old stem arms
  | some b =>
    pay a (stem.take b.depart) + (stem.drop b.depart).sum +
    (arms.take k |>.map (fun t => t.points.sum)).sum +
    pay (tip a stem b) b.points + last (tip a stem b) b.points +
    (arms.drop (k+1) |>.map (fun t => t.points.sum)).sum


private theorem at_arm (arms : List Tail) (k : Nat) (b : Tail)
    (h : arms[k]? = some b) :
    arms = arms.take k ++ b :: arms.drop (k+1) := by
  induction arms generalizing k with
  | nil => simp at h
  | cons a xs ih =>
    cases k with
    | zero =>
      simp at h
      simp [h]
    | succ k =>
      have u := ih k (by simpa using h)
      exact congrArg (fun l => a :: l) u

theorem active (a : Nat) (stem : List Nat) (arms : List Tail) (k : Nat)
    (hk : k < arms.length) :
    activate a stem arms k = old stem arms + a := by
  let b := arms[k]
  have h : arms[k]? = some b := List.getElem?_eq_getElem hk
  have decomp := congrArg (fun xs : List Tail =>
      (xs.map (fun t => t.points.sum)).sum) (at_arm arms k b h)
  have split := congrArg List.sum (List.take_append_drop b.depart stem)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at decomp split
  have e₀ := replace a (stem.take b.depart)
  have e₁ := replace (tip a stem b) b.points
  unfold tip at e₁
  simp only [activate, h, old, tip]
  omega

theorem unused (a : Nat) (stem : List Nat) (arms : List Tail)
    (k : Nat) (h : arms.length ≤ k) :
    activate a stem arms k = old stem arms := by
  simp [activate, List.getElem?_eq_none h]


/- Two requests spending the same parameter would both include
their private endpoints. Only the longer stem has been switched. -/
theorem two_requests (a : Nat) (stem : List Nat) (b c : Tail)
    (_h : b.depart ≤ c.depart) :
    pay a (stem.take c.depart) + (stem.drop c.depart).sum +
    pay (tip a stem b) b.points + last (tip a stem b) b.points +
    pay (tip a stem c) c.points + last (tip a stem c) c.points =
    old stem [b,c] + a + tip a stem b := by
  have split := congrArg List.sum (List.take_append_drop c.depart stem)
  rw [List.sum_append] at split
  have e₀ := replace a (stem.take c.depart)
  have e₁ := replace (tip a stem b) b.points
  have e₂ := replace (tip a stem c) c.points
  simp only [old, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tip] at *
  omega

example : tip 0 [0,1] ⟨2,[0,0]⟩ = 1 := by decide

/- D permanent inputs, E extra inputs actually present, B true inputs.
O and I outgoing and incoming reserved wire slots. N is the number of
required rotation-sum roles at this point, including baseline copies.
P and Q are the two directed flow counts. -/
theorem allocate (D E B O I N P Q : Nat)
    (balance : (B : Int) - O + I = (N : Int) - E + P - Q)
    (capI : I + Q ≤ D) :
    O + N + P ≤ D + B + E ∧
    D+B+E-(O+N+P) = D-(I+Q) ∧
    (D+B+E : Nat) = O + N + P + (D-(I+Q)) := by
  omega


/- After allocating the dedicated wire labels first, order both
lists with those labels and those jobs first. No arbitrary choice of a
different ranking at the destination: use the same job there. -/
variable {L J : Type}

def scheduled (labels : List L) (jobs : List J) (l : L) (j : J) : Prop :=
   ∃ i : Nat, labels[i]? = some l ∧ jobs[i]? = some j

private theorem index {xs : List L} (no : xs.Nodup)
    {x : L} {i j : Nat} (h : xs[i]? = some x) (g : xs[j]? = some x) :
    i = j := by
  induction xs generalizing i j with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.nodup_cons] at no
    cases i <;> cases j
    · rfl
    · simp at h
      subst x
      simp only [List.getElem?_cons_succ] at g
      exact False.elim (no.1 (List.mem_of_getElem? g))
    · simp at g
      subst x
      simp only [List.getElem?_cons_succ] at h
      exact False.elim (no.1 (List.mem_of_getElem? h))
    · exact congrArg Nat.succ (ih no.2 h g)

theorem sole {labels : List L} {jobs : List J}
    (no : labels.Nodup) {l : L} {i j : J}
    (hi : scheduled labels jobs l i) (hj : scheduled labels jobs l j) : i = j := by
  obtain ⟨s,a,b⟩ := hi
  obtain ⟨t,c,d⟩ := hj
  have := index no a c
  subst t
  exact Option.some.inj (b.symm.trans d)

theorem all_jobs {labels : List L} {jobs : List J}
    (h : labels.length = jobs.length) {j : J} (hj : j ∈ jobs) :
    ∃ l ∈ labels, scheduled labels jobs l j := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hj
  have h' : i < labels.length := by omega
  exact ⟨labels[i], List.getElem_mem h', i, List.getElem?_eq_getElem h',
         List.getElem?_eq_getElem hi⟩

theorem swap {labels : List L} {jobs : List J} {l : L} {j : J} :
    scheduled labels jobs l j ↔ scheduled jobs labels j l :=
  ⟨fun ⟨i,a,b⟩ => ⟨i,b,a⟩,fun ⟨i,a,b⟩ => ⟨i,b,a⟩⟩

end UniformGCD.C2ForkChoice
open UniformGCD.C2ForkChoice
#print axioms active
#print axioms unused
#print axioms two_requests
#print axioms allocate
#print axioms sole
#print axioms all_jobs
#print axioms swap
