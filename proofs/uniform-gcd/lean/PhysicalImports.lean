import SharedImports

/-! A single half-orbit family, with either orientation. A request includes
    its number, while its source alone need not identify the request. -/
namespace UniformGCD.Joint
open Choice
variable {X J K T Y R : Type}

/-- The row index runs over requests, not over points. Only the designated
    interval of ranks is released. -/
def block (special selected : X → Prop) (rank start width : X → Nat) :
    Choice.Change X where
  special := special
  selected := selected
  permanent := fun x => rank x < start x ∨ start x + width x ≤ rank x

theorem block_iff (special selected : X → Prop) (rank start width : X → Nat) (x : X) :
    (block special selected rank start width).cancel x ↔
      special x ∧ selected x ∧ ∃ d, d < width x ∧ rank x = start x + d := by
  constructor
  · rintro ⟨hs,hp,hx⟩
    change ¬(rank x < start x ∨ start x + width x ≤ rank x) at hp
    exact ⟨hs,hx,rank x - start x,by omega,by omega⟩
  · rintro ⟨hs,hx,d,hd,he⟩
    exact ⟨hs,fun h => by
      change rank x < start x ∨ start x + width x ≤ rank x at h
      omega,hx⟩

namespace Choice

variable (F : Choice X J K T Y) (c : Change X)
  (shift : Int → Y → Y) (q : Y → Int) (time : X × J → Int)

/-- The point that reappears is measured from the old role. The movement
    from the new position to the old requester may use a different motion.
    Neither the old role nor the requester's point is treated as the root. -/
theorem return_image (box : Y → R) (home : R → Y → Y)
    (add : ∀ i j y, shift i (shift j y) = shift (i+j) y)
    (loc : ∀ y, F.pool y → home (box y) y = shift (-(q y)) y)
    (inj : ∀ r u v, home r u = home r v → u = v)
    (a : X × J) (ha : c.cancel a.1)
    (step : Int → Y → Y) (role : Y → Y) (origin : Y) (p b : Int)
    (sum : ∀ i j y, step i (step j y) = step (i+j) y)
    (fold : F.ticket a = shift (time a) (role (step b origin))) :
    let y := F.ticket a
    let u := step p origin
    let z := shift (time a - q y) (role (step (b-p) u))
    F.position c shift q time y = z ∧ F.vacant c box home (box y) z := by
  intro y u z
  obtain ⟨atEnd,free⟩ := F.returns c box home shift q time a ha loc inj
  have e : F.position c shift q time y = z := by
    rw [atEnd]
    unfold z u
    rw [sum, show b-p+p = b by omega]
    have key := congrArg (shift (-q y)) fold
    exact key.trans (by
      rw [add,show -q y + time a = time a - q y by omega])
  exact ⟨e, e ▸ free⟩

/-- Request positions and used or unused pool positions live in one
    physical plane. The origin of a request can recur at different times. -/
noncomputable def markedPosition (src : X → Y) (clock : X → Int) :
    X ⊕ {y : Y // F.pool y} → Y
  | .inl x => shift (-(clock x)) (src x)
  | .inr y => F.position c shift q time y.val

theorem marked_unique (src : X → Y) (clock : X → Int) (band : Y → Prop)
    (root : ∀ x, band (src x) ∧ ¬F.pool (src x)) (part : ∀ y, F.pool y → band y)
    (once : ∀ u v, band u → band v → ∀ i j, shift i u = shift j v → u = v)
    (period : ∀ x z, shift (-(clock x)) (src x) = shift (-(clock z)) (src x) →
      clock x = clock z)
    (window : ∀ x z, src x = src z → clock x = clock z → x = z)
    (u v : X ⊕ {y : Y // F.pool y})
    (eq : F.markedPosition c shift q time src clock u =
      F.markedPosition c shift q time src clock v) : u = v := by
  have cross (x : X) (y : {y : Y // F.pool y})
      (h : shift (-(clock x)) (src x) = F.position c shift q time y.val) : False := by
    have e := once _ _ (root x).1 (part _ y.property) _ _ h
    exact (root x).2 (e.symm ▸ y.property)
  cases u with
  | inl x =>
    cases v with
    | inl z =>
      have e := once _ _ (root x).1 (root z).1 _ _ eq
      change shift (-(clock x)) (src x) = shift (-(clock z)) (src z) at eq
      rw [←e] at eq
      exact congrArg Sum.inl (window _ _ e (period _ _ eq))
    | inr y => exact (cross x y eq).elim
  | inr y =>
    cases v with
    | inl x => exact (cross x y eq.symm).elim
    | inr z =>
      exact congrArg Sum.inr (Subtype.ext (once _ _ (part _ y.property)
        (part _ z.property) _ _ eq))

end Choice
end UniformGCD.Joint

#print axioms UniformGCD.Joint.block_iff
#print axioms UniformGCD.Joint.Choice.return_image
#print axioms UniformGCD.Joint.Choice.marked_unique
