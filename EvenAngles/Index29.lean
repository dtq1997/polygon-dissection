import EvenAngles.Structure29

/- §4.4. Index all the original placements, including both members
   of each pair. Both signs in a pair have the same orientation. -/
noncomputable section
namespace RegularDissection.EvenAngles.Placement
open Pentagon Finset Series
open scoped ComplexConjugate
variable {n k d : ℕ} {f : Fin k → Plane ≃ᵢ Plane}
  {θ : Fin d → ℝ} (p : ∀ i, Placement (f i)) (s : Scale)

def side (b : Bool) := if b then (positive p)ᶜ else positive p

theorem in_side (i : Fin k) (b : Bool) : i ∈ side p b ↔ (p i).rev = b := by
  cases b <;> simp [side,positive]

abbrev Leftovers (b : Bool) := Support.live (side p b) (degree p s) (multiplier p)
abbrev Cancelled (b : Bool) := Support.dead (side p b) (degree p s) (multiplier p)

structure Grouping (n d : ℕ) where
  e : (Bool ⊕ (Fin d × Bool)) ≃ Fin k
  first : ∀ b, (p (e (.inl b))).rev = b
  torsion : ((p (e (.inl false))).u * (p (e (.inl true))).u)^n = 1
  orient : ∀ i, (p (e (.inr (i,true)))).rev = (p (e (.inr (i,false)))).rev
  opposite : ∀ i, (p (e (.inr (i,true)))).u = -(p (e (.inr (i,false)))).u

namespace Top
variable {p s}

theorem both (h : Top p s n θ) (b : Bool) :
    Support.Sharp (side p b) (degree p s) (multiplier p) (s.L ∘ θ) ∧
      (Leftovers p s b).card = 1 := by
  cases b
  · exact ⟨h.groups,h.one⟩
  exact ⟨h.groups.swap,h.groups.sides.symm.trans h.one⟩

theorem single_index (h : Top p s n θ) (b : Bool) :
    ∃ i, (p i).rev = b ∧ Leftovers p s b = {degree p s i} ∧
      ((side p b).filter fun j => degree p s j = degree p s i) = {i} ∧
      Support.weight (side p b) (degree p s) (multiplier p) (degree p s i) = multiplier p i := by
  obtain ⟨data,one⟩ := h.both b
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨i,hi,rfl,he,hw⟩ := Support.singleton data.nz data.cost
    (show x ∈ Leftovers p s b by rw [hx]; simp)
  exact ⟨i,(in_side p i b).mp hi,hx,he,hw⟩

theorem roots (h : Top p s n θ) (ho : Odd n) (r : Bool → Fin k)
    (hr : ∀ b, Leftovers p s b = {degree p s (r b)})
    (hw : ∀ b, Support.weight (side p b) (degree p s) (multiplier p)
      (degree p s (r b)) = multiplier p (r b)) :
    ((p (r false)).u * (p (r true)).u)^n = 1 := by
  have e (b) : factor p s.L n (side p b) =
      AddMonoidAlgebra.single (degree p s (r b)) (multiplier p (r b)^n) := by
    have a := (h.both b).1.pow_terms ho
    rw [show Support.live (side p b) (degree p s) (multiplier p) = _ from hr b,
      sum_singleton,hw] at a
    exact a
  have eq : factor p s.L n (side p true) =
      Series.flip (starRingEnd ℂ) (factor p s.L n (side p false)) := h.match_n
  rw [e,e,flip_term] at eq
  have u := congrArg (total (K:=ℂ)) eq
  simp only [total,AddMonoidAlgebra.liftNCRingHom_single,RingHom.id_apply,
    MonoidHom.one_apply,mul_one] at u
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_mul,Circle.coe_one,mul_pow]
  change multiplier p (r false)^n * multiplier p (r true)^n = 1
  rw [u,← Complex.inv_eq_conj (show ‖multiplier p (r false)^n‖=1 by
    rw [norm_pow,Circle.norm_coe,one_pow]),mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero _))]

theorem grouping (h : Top p s n θ) (ho : Odd n) : Nonempty (Grouping p n d) := by
  choose r hr sr fr wr using h.single_index
  let D := (b : Bool) × ↥(Cancelled p s b)
  have len : Fintype.card D = d := by
    have e := h.groups.length
    rw [h.one] at e
    dsimp [D]
    rw [Fintype.card_sigma,Fintype.sum_bool]
    simp only [Fintype.card_coe,Cancelled,side,ite_true,Bool.false_eq_true,ite_false]
    omega
  let q := Fintype.equivOfCardEq (show Fintype.card (Fin d) = Fintype.card D by rw [len,Fintype.card_fin])
  have ex (i : Fin d) : ∃ j l : Fin k, j ≠ l ∧
      ((side p (q i).1).filter fun w => degree p s w = (q i).2.val) = {j,l} ∧
      multiplier p l = -multiplier p j :=
    Support.opposite (h.both (q i).1).1.nz (h.both (q i).1).1.cost (q i).2.property
  choose j l _ pair neg using ex
  let a : Bool ⊕ (Fin d × Bool) → Fin k := Sum.elim r (fun ib => if ib.2 then l ib.1 else j ib.1)
  have surj : Function.Surjective a := by
    intro w
    let b := (p w).rev
    have m : w ∈ side p b := (in_side p w b).mpr rfl
    have mem : degree p s w ∈ Leftovers p s b ∪ Cancelled p s b := by
      rw [Leftovers,Cancelled,Support.partition]
      exact mem_image_of_mem _ m
    rcases mem_union.mp mem with live|dead
    · rw [sr,mem_singleton] at live
      have hw : w ∈ (side p b).filter (fun i => degree p s i = degree p s (r b)) := mem_filter.mpr ⟨m,live⟩
      rw [fr,mem_singleton] at hw
      exact ⟨.inl b,hw.symm⟩
    obtain ⟨i,hi⟩ := q.surjective ⟨b,⟨_,dead⟩⟩
    have hw : w ∈ (side p (q i).1).filter (fun v => degree p s v = (q i).2.val) := by
      rw [hi]; exact mem_filter.mpr ⟨m,rfl⟩
    rw [pair,mem_insert,mem_singleton] at hw
    rcases hw with hw|hw
    · exact ⟨.inr (i,false),hw.symm⟩
    exact ⟨.inr (i,true),hw.symm⟩
  have size : Fintype.card (Bool ⊕ (Fin d × Bool)) = Fintype.card (Fin k) := by
    have := h.groups.bound
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega
  let e := Equiv.ofBijective a ((Fintype.bijective_iff_surjective_and_card a).mpr ⟨surj,size⟩)
  refine ⟨e,hr,h.roots ho r sr wr,fun i => ?_,fun i => Circle.ext ?_⟩
  · have obs (w) (hw : w ∈ ({j i,l i} : Finset (Fin k))) : (p w).rev = (q i).1 :=
      (in_side p w _).mp (mem_filter.mp ((pair i).symm ▸ hw)).1
    exact (obs (l i) (by simp)).trans (obs (j i) (by simp)).symm
  · rw [Circle.coe_neg]
    exact neg i

#print axioms grouping
end Top
end RegularDissection.EvenAngles.Placement
