import C3Prefix
import C2Actual
import C2ForkChoice

namespace UniformGCD.C3Prefix
variable {R X : Type} (back : Nat → R → R → X → X)
/-- Bound the entire failing chain by summing one-step bounds in an ordered
    additive scale. This does not assume the terminal bad point is near x. -/
theorem near_failure_bounded {D : Type} [LE D] (dist : X → X → D)
    (rad : Nat → D) (step : D)
    (base : ∀ y, dist y y ≤ rad 0)
    (tri : ∀ i x y z, dist x y ≤ step → dist y z ≤ rad i → dist x z ≤ rad (i+1))
    (U : X → Prop) (i : Nat) (k : R) (x : X)
    (small : ∀ j, j < i → ∀ k l x, dist x (back j k l x) ≤ step)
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
    obtain ⟨z, hz, close⟩ := ih _ _ (fun j hj => small j (by omega)) nf
    exact none ⟨z, hz, tri i _ _ _ (small i (Nat.lt_succ_self i) k l x) close⟩

end UniformGCD.C3Prefix
namespace UniformGCD.C3Prefix.Execution
variable {A R X Y : Type} (U : A → X → Prop) (b : A → Nat)
  (toRep : A → R → X → Y) (move undo : A → Nat → R → X → X)

variable (rightInv : ∀ a i k x, move a i k (undo a i k x) = x)
  (leftInv : ∀ a i k p, undo a i k (move a i k p) = p)
  (initial : ∀ a k x a' k' x', U a x → U a' x' →
    toRep a k x = toRep a' k' x' → a = a' ∧ k = k' ∧ x = x')

/- Distance control is needed only before the actual target number of visits.
    The witness comes from the actual count, not from a virtual matching. -/
include rightInv leftInv initial in
theorem actual_near {D : Type} [LE D] (dist : X → X → D)
    (rad : Nat → D) (step : D)
    (base : ∀ y, dist y y ≤ rad 0)
    (tri : ∀ i x y z, dist x y ≤ step → dist y z ≤ rad i → dist x z ≤ rad (i+1))
    (a : A) (k : R) (x : X) (hx : U a x) (length m : Nat) (hm : 0 < m)
    (small : ∀ i, i < m → ∀ k l x, dist x (pull move undo a i k l x) ≤ step)
    (hb : b a = length % m)
    (need : 0 < (length - count U b toRep move undo (toRep a k x) (b a)) % m) :
    ∃ z, ¬ U a z ∧ dist x z ≤ rad (b a) := by
  obtain ⟨w,hw,bad⟩ := actual_failure U b toRep move undo rightInv leftInv initial
    a k x hx length m hb need
  have hbm : b a < m := hb.symm ▸ Nat.mod_lt length hm
  exact near_failure_bounded (pull move undo a) dist rad step base tri (U a) (b a) k x
    (fun i hi => small i (Nat.lt_trans hi hbm))
    (fun ok => bad ((expand _ _ _ _ _).mp ok w hw))

/- Initial acceptance checks every role, so no reserved representative
    can be visited in any round or at any successful step. -/
include rightInv in
theorem disjoint_all (S : Y → Prop) (valid : A → X → R → Prop)
    (edges : ∀ a x, U a x → ∀ k, valid a x k ∧ ¬S (toRep a k x))
    (i : Nat) (y : Y) (hy : S y) : count U b toRep move undo y i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have no := never_visited U b toRep move undo rightInv S
      (fun a k x h => (edges a x h k).2) i y hy
    rw [count, ih, ite_eq_right no]
end UniformGCD.C3Prefix.Execution
#print axioms UniformGCD.C3Prefix.Execution.actual_near
#print axioms UniformGCD.C3Prefix.Execution.disjoint_all
#print axioms UniformGCD.C3Prefix.near_failure_bounded

/- One side of one radial class. X contains the source and request number.
   J is the type of nonzero roles, K indexes rows (without the time).
   Marking and isolation refer to all legal options, including unchosen ones. -/
namespace UniformGCD.Joint
open scoped Classical
variable {X J K T Y R : Type}

structure Choice (X J K T Y : Type) where
  pool : Y → Prop
  row : X → K
  mark : K → T → Prop
  legal : X → T → Prop
  mate : X → T → J → Y
  pick : X → T
  ok : ∀ x, legal x (pick x)
  inside : ∀ x t, legal x t → ∀ j, pool (mate x t j)
  lit : ∀ x, mark (row x) (pick x)
  separate : ∀ x z t u j k, legal x t → legal z u → row x = row z →
    mate x t j = mate z u k → x = z ∧ j = k
  unblocked : ∀ x z u j k, legal z u → row x ≠ row z →
    mate x (pick x) j = mate z u k → ¬ mark (row z) u

namespace Choice
variable (F : Choice X J K T Y)

def ticket (a : X × J) := F.mate a.1 (F.pick a.1) a.2

theorem legal_ticket (a : X × J) : F.pool (F.ticket a) :=
  F.inside a.1 _ (F.ok a.1) a.2

theorem unique (a b : X × J) (e : F.ticket a = F.ticket b) : a = b := by
  by_cases h : F.row a.1 = F.row b.1
  · have h' := F.separate _ _ _ _ _ _ (F.ok a.1) (F.ok b.1) h e
    exact Prod.ext h'.1 h'.2
  · exact (F.unblocked _ _ _ _ _ (F.ok b.1) h e (F.lit b.1)).elim

/-- A switch may release any subset of the nonpermanent special requests.
    All roles of a request obey the same rule. -/
structure Change (X : Type) where
  special : X → Prop
  permanent : X → Prop
  selected : X → Prop

def Change.cancel (c : Change X) (x : X) :=
  c.special x ∧ ¬c.permanent x ∧ c.selected x

variable (c : Change X)

def free (y : Y) : Prop :=
  F.pool y ∧ ¬∃ a : X × J, ¬c.cancel a.1 ∧ F.ticket a = y

theorem split_free (y : Y) :
    F.free c y ↔
    (F.pool y ∧ ¬((∃ a : X × J, c.special a.1 ∧ F.ticket a = y) ∨
      (∃ a : X × J, ¬c.special a.1 ∧ F.ticket a = y))) ∨
    (∃ a : X × J, c.special a.1 ∧ c.cancel a.1 ∧ F.ticket a = y) :=
  C3Prefix.unused F.ticket F.pool (fun a => c.special a.1) (fun a => c.cancel a.1)
    F.legal_ticket F.unique (fun _ h => h.1) y

theorem released (a : X × J) : F.free c (F.ticket a) ↔ c.cancel a.1 := by
  constructor
  · intro hf
    exact Classical.byContradiction fun hn => hf.2 ⟨a,hn,rfl⟩
  · intro ha
    refine ⟨F.legal_ticket a,?_⟩
    rintro ⟨b,hb,e⟩
    have := F.unique b a e
    subst b
    exact hb ha

theorem protected_ticket (a : X × J) (hp : c.permanent a.1) : ¬F.free c (F.ticket a) :=
  fun h => ((F.released c a).mp h).2.1 hp

/- Construct the region in physical coordinates by subtracting the images
   of retained requests from the whole eligible region, one root at a time. -/
variable (box : Y → R) (home : R → Y → Y)
def vacant (r : R) (p : Y) : Prop :=
  (∃ y, F.pool y ∧ box y = r ∧ home r y = p) ∧
  ¬∃ a : X × J, ¬c.cancel a.1 ∧ box (F.ticket a) = r ∧ home r (F.ticket a) = p

theorem physical (r : R) (inj : ∀ u v, home r u = home r v → u = v) (y : Y) :
    F.vacant c box home r (home r y) ↔ F.free c y ∧ box y = r := by
  constructor
  · rintro ⟨⟨z,hz,hb,e⟩,no⟩
    obtain rfl := inj z y e
    refine ⟨⟨hz,?_⟩,hb⟩
    rintro ⟨a,ha,ea⟩
    exact no ⟨a,ha,(congrArg box ea).trans hb,congrArg (home r) ea⟩
  · rintro ⟨⟨hy,no⟩,hb⟩
    refine ⟨⟨y,hy,hb,rfl⟩,?_⟩
    rintro ⟨a,ha,_,ea⟩
    exact no ⟨a,ha,inj _ _ ea⟩

/-- For a separate ordinary list, the reserved part is precisely the
    retained special tickets. This derives the vacancy law from images. -/
theorem law (r : R) (inj : ∀ u v, home r u = home r v → u = v) (y : Y) :
    F.vacant c box home r (home r y) ↔ F.pool y ∧ box y = r ∧
      (¬∃ a : X × J, c.special a.1 ∧ ¬c.cancel a.1 ∧ F.ticket a = y) ∧
      (¬∃ a : X × J, ¬c.special a.1 ∧ F.ticket a = y) := by
  rw [F.physical c box home r inj]
  constructor
  · rintro ⟨⟨hy,no⟩,hb⟩
    refine ⟨hy,hb,?_,?_⟩
    · rintro ⟨a,_,ha,e⟩
      exact no ⟨a,ha,e⟩
    · rintro ⟨a,hn,e⟩
      exact no ⟨a,fun hc => hn hc.1,e⟩
  · rintro ⟨hy,hb,hs,ho⟩
    refine ⟨⟨hy,?_⟩,hb⟩
    rintro ⟨a,ha,e⟩
    by_cases h : c.special a.1
    · exact hs ⟨a,h,ha,e⟩
    · exact ho ⟨a,h,e⟩

variable (shift : Int → Y → Y) (q : Y → Int) (time : X × J → Int)

noncomputable def stopAt (y : Y) : Int :=
  if h : ∃ a : X × J, ¬c.cancel a.1 ∧ F.ticket a = y then time h.choose else q y

noncomputable def position (y : Y) := shift (-(F.stopAt c q time y)) y

theorem retained (a : X × J) (ha : ¬c.cancel a.1) :
    F.position c shift q time (F.ticket a) = shift (-(time a)) (F.ticket a) := by
  have h : ∃ b : X × J, ¬c.cancel b.1 ∧ F.ticket b = F.ticket a := ⟨a,ha,rfl⟩
  rw [position, stopAt, dite_eq_left h, F.unique _ a h.choose_spec.2]

theorem returns (a : X × J) (ha : c.cancel a.1)
    (loc : ∀ y, F.pool y → home (box y) y = shift (-(q y)) y)
    (inj : ∀ r u v, home r u = home r v → u = v) :
    let y := F.ticket a
    F.position c shift q time y = shift (-(q y)) y ∧
    F.vacant c box home (box y) (F.position c shift q time y) := by
  intro y
  have hf : F.free c y := (F.released c a).mpr ha
  have he : F.position c shift q time y = shift (-(q y)) y := by
    rw [position, stopAt, dite_eq_right hf.2]
  refine ⟨he,?_⟩
  rw [he, ←loc y hf.1]
  exact (F.physical c box home _ (inj _) y).mpr ⟨hf,rfl⟩

/-- Compare actual locations in one band, with either choice of direction.
    This also compares a released ticket with a permanent one. -/
theorem position_unique
    (once : ∀ u v, F.pool u → F.pool v → ∀ i j, shift i u = shift j v → u = v)
    (a b : X × J)
    (h : F.position c shift q time (F.ticket a) = F.position c shift q time (F.ticket b)) :
    a = b :=
  F.unique a b (once _ _ (F.legal_ticket a) (F.legal_ticket b) _ _ h)

end Choice
end UniformGCD.Joint
open UniformGCD.Joint.Choice
#print axioms UniformGCD.Joint.Choice.unique
#print axioms split_free
#print axioms released
#print axioms protected_ticket
#print axioms physical
#print axioms law
#print axioms retained
#print axioms returns
#print axioms position_unique

namespace UniformGCD.Joint

/-- Arbitrary block of new deletions, including the two gaps and the
    residual requests on both sides. The cutoff can be negative. -/
theorem signed_switch (nominal q : Int) (m p e D : Nat) (hm : 0 < m)
    (before : e ≤ p) (room : (p : Int) + D ≤ nominal - q) :
    let L := (nominal - q).toNat
    let t := (p-e)%m
    let h := (L-e-t-D)%m
    (L : Int) = nominal - q ∧ t < m ∧ h < m ∧ e+t ≤ p ∧ (p-e-t)%m = 0 ∧
    e+t+D+h ≤ L ∧ (L-e-t-D-h)%m = 0 ∧
    (∀ d, d < D → (p+d)%m = (e+(t+d))%m) := by
  exact ⟨by omega, C2Actual.switch p e _ m D hm before (by omega)⟩

/-- In the single replacement case, first subtract the signed cutoff.
    Both gaps of the new deletion are multiples of m. -/
theorem one_switch (nominal q : Int) (m p : Nat) (hm : 1 < m)
    (room : (p : Int) + 1 ≤ nominal - q)
    (res : (nominal - q).toNat % m = 1) (hp : p % m = 0) :
    let L := (nominal - q).toNat
    (L : Int) = nominal - q ∧ (p - 0) % m = 0 ∧ (L - 0 - (p-0)%m - 1)%m = 0 ∧
    (L - (p+1))%m = 0 := by
  intro L
  have hL : p+1 ≤ L := by unfold L; omega
  have sw := signed_switch nominal q m p 0 1 (by omega) (by omega) (by omega)
  have r : L%m = 1 := res
  have tail : (L-1)%m = 0 := by
    have := Nat.div_add_mod L m
    rw [show L-1 = m*(L/m) by omega, Nat.mul_mod_right]
  have shift : L-(p+1) = L-1-p := by omega
  have e : L-1 = L-1-p+p := by omega
  have hz : (L-1-p)%m = 0 := by
    have h := congrArg (fun z => z%m) e
    change (L-1)%m = (L-1-p+p)%m at h
    rw [tail, Nat.add_mod, hp, Nat.add_zero, Nat.mod_mod] at h
    exact h.symm
  refine ⟨sw.1, ?_, ?_, by rw [shift,hz]⟩
  · simpa only [Nat.sub_zero] using hp
  · simpa only [Nat.sub_zero,hp] using tail

open C2ForkChoice

/-- Branch index for a scheduled job. Every label has one job, and all
    scheduling witnesses for that label select the same arm. -/
theorem scheduled_branch {L J : Type} (labels : List L) (jobs : List J)
    (no : labels.Nodup) (size : labels.length = jobs.length)
    (l : L) (hl : l ∈ labels) (branch : J → Nat)
    (a : Nat) (stem : List Nat) (arms : List Tail)
    (valid : ∀ j, scheduled labels jobs l j → branch j < arms.length) :
    ∃ k, (∀ j, scheduled labels jobs l j → branch j = k) ∧
      activate a stem arms k = old stem arms + a := by
  obtain ⟨j,_,h⟩ := all_jobs size.symm hl
  have used := swap.mpr h
  exact ⟨branch j, fun _ g => congrArg branch (sole no g used),
    active _ _ _ _ (valid _ used)⟩

/-- One record per parameter cell and label. A missing arm means the
    default groups remain unchanged. -/
structure Cell where
  input : Nat
  stem : List Nat
  arms : List Tail
  index : Nat

def Cell.added (c : Cell) := if c.index < c.arms.length then c.input else 0
def Cell.after (c : Cell) := activate c.input c.stem c.arms c.index
def Cell.before (c : Cell) := old c.stem c.arms

theorem cells (cs : List Cell) :
    (cs.map Cell.after).sum = (cs.map Cell.before).sum + (cs.map Cell.added).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have e : c.after = c.before + c.added := by
      unfold Cell.after Cell.before Cell.added
      split
      · exact active _ _ _ _ ‹_›
      · rw [C2ForkChoice.unused _ _ _ _ (by omega), Nat.add_zero]
    simp only [List.map_cons, List.sum_cons, e, ih]
    omega

end UniformGCD.Joint

#print axioms UniformGCD.Joint.signed_switch
#print axioms UniformGCD.Joint.one_switch
#print axioms UniformGCD.Joint.scheduled_branch
#print axioms UniformGCD.Joint.cells
