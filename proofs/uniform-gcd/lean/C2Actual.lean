import Init
/-! [Codex] Local C=2 audit. No metric or regularity assumptions on the entrance.
    A physical slot can be decoded using a single domain and its predecessor.
    The two counts on a column are read from actual slots, not nominal widths. -/
namespace UniformGCD.C2Actual
variable {X A : Type} (back : X → X) (E : X → Prop)

def retreat (x : X) : Nat → X
  | 0 => x
  | n+1 => back (retreat x n)

def firstAt (x : X) (n : Nat) : Prop :=
  (∀ i, i ≤ n → E (retreat back x i)) ∧ ¬ E (retreat back x (n+1))

theorem first_unique {x : X} {i j : Nat}
    (p : firstAt back E x i) (q : firstAt back E x j) : i = j := by
  have a : ¬ i+1 ≤ j := fun h => p.2 (q.1 _ h)
  have b : ¬ j+1 ≤ i := fun h => q.2 (p.1 _ h)
  omega

def walk (step : X → X) (z : X) : Nat → X
  | 0 => z
  | n+1 => step (walk step z n)

theorem undo (step : X → X) (inv : ∀ x, back (step x) = x)
    (z : X) (n i : Nat) (h : i ≤ n) :
    retreat back (walk step z n) i = walk step z (n-i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [retreat, ih (by omega), show n-i = n-(i+1)+1 by omega, walk, inv]

theorem from_walk (step : X → X) (inv : ∀ x, back (step x) = x)
    (z : X) (n : Nat) (past : ¬ E (back z))
    (all : ∀ i, i ≤ n → E (walk step z i)) :
    firstAt back E (walk step z n) n ∧ retreat back (walk step z n) n = z := by
  have hh := undo back step inv z n n (Nat.le_refl _)
  rw [Nat.sub_self, walk] at hh
  refine ⟨⟨?_,?_⟩, hh⟩
  · intro i hi
    rw [undo back step inv z n i hi]
    exact all _ (by omega)
  · rwa [retreat, hh]

/-- The selector is evaluated on the actual first point. No disjoint radial
    ranges, common waits, or uniqueness of the forward placements is assumed. -/
theorem origin (step : X → X) (inv : ∀ x, back (step x) = x)
    (key : X → A) (wait : A → Nat) {z u : X} {i j : Nat}
    (pz : ¬ E (back z)) (pu : ¬ E (back u))
    (az : ∀ t, t ≤ wait (key z) + i → E (walk step z t))
    (au : ∀ t, t ≤ wait (key u) + j → E (walk step u t))
    (same : walk step z (wait (key z) + i) = walk step u (wait (key u) + j)) :
    z = u ∧ key z = key u ∧ i = j := by
  obtain ⟨hz,ez⟩ := from_walk back E step inv z _ pz az
  obtain ⟨hu,eu⟩ := from_walk back E step inv u _ pu au
  rw [same] at hz ez
  have e := first_unique back E hz hu
  rw [e,eu] at ez
  subst u
  exact ⟨rfl,rfl, Nat.add_left_cancel e⟩

/-- Index on the H arc grows outwards. All surviving points below b have
    their next Kth point in the first batch's complement, or lie in its last K. -/
theorem column {b K t : Nat} (hb : K ≤ b) (ht : t < b) :
    (t+K < b ↔ t < b-K) ∧
    (¬ t+K < b ↔ ∃ j : Nat, (j < K ∧ t = b-K+j) ∧ ∀ l, (l < K ∧ t = b-K+l) → l = j) := by
  constructor
  · omega
  constructor
  · intro h
    refine ⟨t-(b-K), ⟨by omega, by omega⟩, ?_⟩
    rintro j ⟨_,_⟩
    omega
  · rintro ⟨j,⟨_,_⟩,_⟩
    omega

/-- Every position in the last K = m*k slots has unique packet and role. -/
theorem chunks {m k j : Nat} (hm : 0 < m) (hj : j < m*k) :
    j/m < k ∧ j%m < m ∧ m*(j/m)+j%m = j ∧
    ∀ a b, b < m → m*a+b = j → a = j/m ∧ b = j%m := by
  refine ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm]),
    Nat.mod_lt j hm, Nat.div_add_mod j m, ?_⟩
  intro a b h e
  subst j
  rw [Nat.add_comm (m*a), Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Recover the cutoff rather than assuming the passing set is an interval. -/
theorem cutoff (P : Nat → Prop) (backwards : ∀ i, P (i+1) → P i)
    (N : Nat) (hit : ¬ P N) : ∃ b ≤ N, ∀ t, P t ↔ t < b := by
  classical
  have prev : ∀ {i j : Nat}, i ≤ j → P j → P i := by
    intro i j hij hj
    induction hij with
    | refl => exact hj
    | step _ ih => exact ih (backwards _ hj)
  induction N with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun t => ⟨fun h => False.elim (hit (prev (Nat.zero_le t) h)),
      fun h => False.elim (Nat.not_lt_zero t h)⟩⟩
  | succ n ih =>
    by_cases hn : P n
    · refine ⟨n+1,Nat.le_refl _,fun t => ⟨?_,?_⟩⟩
      · intro ht
        by_cases lt : t < n+1
        · exact lt
        · exact False.elim (hit (prev (by omega) ht))
      · exact fun h => prev (by omega) hn
    · obtain ⟨b,hb,he⟩ := ih hn
      exact ⟨b,by omega,he⟩

/-- Along one actual column test `P` at the candidate position and at m*k
    steps further. Recover the start and all physical roles of the second batch
    from these tests, backward propagation and the initial runway. The index N
    can itself be forced false by the hard radial cutoff. -/
theorem actual_packets (P : Nat → Prop) (backwards : ∀ i, P (i+1) → P i)
    (N m k : Nat) (hm : 0 < m) (stop : ¬ P N)
    (room : ∀ t, t < m*k → P t) :
    ∃ start, start + m*k ≤ N ∧
      (∀ t, P (t+m*k) ↔ t < start) ∧
      (∀ t, (P t ∧ ¬ P (t+m*k)) ↔
        ∃ a b, a < k ∧ b < m ∧ t = start + (m*a+b) ∧
        ∀ i j, i < k → j < m → t = start + (m*i+j) → i = a ∧ j = b) := by
  obtain ⟨endp,hbound,hP⟩ := cutoff P backwards N stop
  have len : m*k ≤ endp := by
    by_cases h : endp < m*k
    · exact False.elim (Nat.lt_irrefl _ ((hP _).mp (room endp h)))
    · omega
  refine ⟨endp-m*k,by omega,?_,?_⟩
  · intro t
    rw [hP]
    omega
  · intro t
    rw [hP,hP]
    constructor
    · rintro ⟨ht,hf⟩
      obtain ⟨j,⟨hj,eq⟩,_⟩ := (column len ht).2.mp hf
      obtain ⟨h1,h2,h3,unique⟩ := chunks hm hj
      refine ⟨j/m,j%m,h1,h2,by rw [h3,eq],?_⟩
      intro a b _ hb e
      exact unique a b hb (Nat.add_left_cancel (e.symm.trans eq))
    · rintro ⟨a,b,ha,hb,he,_⟩
      have h := Nat.mul_le_mul_left m (show a+1 ≤ k by omega)
      rw [Nat.mul_succ] at h
      omega

/-- Packet tests are made at H^K x, with H^0 x included in the passing arc.
    On B let a mean R≥r_A, above mean S>h, last mean S≤d. -/
theorem split (a above last first ahead : Prop)
    [Decidable a] [Decidable above] [Decidable last] [Decidable first] [Decidable ahead]
    (early : ¬a → ¬above → first) (late : a → first → ¬above)
    (low : last → first) (sub : ¬above → ¬last → ahead → first) :
    (if ¬a ∧ above then 1 else 0) + (if a ∧ ¬first then 1 else 0) +
    (if ¬above ∧ first ∧ ¬last ∧ ¬ahead then 1 else 0) +
    (if ¬above ∧ (last ∨ ahead) then 1 else 0) = (1:Nat) := by
  by_cases ha : a <;> by_cases hh : above <;> by_cases hl : last <;>
    by_cases hf : first <;> by_cases hw : ahead <;> simp_all

/-- The D ordinary late requests of state 0 become the D-point block in state 1.
    The offset d is measured from the beginning of that block. -/
theorem switch (p e L m D : Nat) (hm : 0 < m) (he : e ≤ p) (hl : p+D ≤ L) :
    let t := (p-e)%m
    let h := (L-e-t-D)%m
    t < m ∧ h < m ∧ e+t ≤ p ∧ (p-e-t)%m = 0 ∧ e+t+D+h ≤ L ∧ (L-e-t-D-h)%m = 0 ∧
    (∀ d, d < D → (p+d)%m = (e+(t+d))%m) := by
  intro t h
  have ht : t ≤ p-e := Nat.mod_le _ _
  have hh : h ≤ L-e-t-D := Nat.mod_le _ _
  have clear (n : Nat) : (n-n%m)%m = 0 := by
    have u := Nat.div_add_mod n m
    rw [show n-n%m = m*(n/m) by omega, Nat.mul_mod_right]
  refine ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, by omega, clear _, by omega, clear _, ?_⟩
  intro d _
  have eq : p+d = p-e-t+(e+(t+d)) := by omega
  rw [eq, Nat.add_mod, show (p-e-t)%m = 0 from clear _, Nat.zero_add, Nat.mod_mod]

end UniformGCD.C2Actual
open UniformGCD.C2Actual
#print axioms first_unique
#print axioms undo
#print axioms from_walk
#print axioms origin
#print axioms column
#print axioms chunks
#print axioms cutoff
#print axioms actual_packets
#print axioms UniformGCD.C2Actual.split
#print axioms UniformGCD.C2Actual.switch
