import EvenAngles.Small
import Mathlib.Tactic.FieldSimp

/- Input from an outer side after translation of the prototype.
   vanishing is independent of the second coordinate moment. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Filter Topology

structure Sums where
  a : Params → ℂ
  b : Params → ℂ
  c : Params → ℂ
  e : Params → ℂ

namespace Sums

def remTerm (s : Sums) (p : Params) : ℂ :=
  2 * (s.a p * s.b p - s.c p * s.e p) + p.1 * (s.a p - s.c p)

def eqs (s : Sums) (p : Params) (R : ℂ) : Prop :=
  ∃ E F : ℂ,
    (1 + 2*p.1*s.a p)*E + (1 + 2*s.e p/p.1)*F = R ∧
    (1 + 2*p.1*s.c p)*E + (1 + 2*s.b p/p.1)*F = R

theorem vanishing {s : Sums} {p : Params} {R : ℂ} (he : s.eqs p R)
    (ht : p.1 ≠ 0) (ha : s.a p ≠ s.c p)
    (hz : s.b p - s.e p + p.1 * s.remTerm p = 0) : R = 0 := by
  obtain ⟨E,F,h₁,h₂⟩ := he
  have hd : (1 + 2*p.1*s.a p)*(1 + 2*s.b p/p.1) -
      (1 + 2*p.1*s.c p)*(1 + 2*s.e p/p.1) = 0 := by
    unfold remTerm at hz
    field_simp
    linear_combination 2 * hz
  have hr : 2*p.1*(s.a p - s.c p)*R = 0 := by
    linear_combination (1 + 2*p.1*s.c p)*h₁ - (1 + 2*p.1*s.a p)*h₂ + F*hd
  exact (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ht)
    (sub_ne_zero.mpr ha))

def regular (s : Sums) : Prop :=
  ContDiffAt ℂ 1 s.a 0 ∧ ContDiffAt ℂ 1 s.b 0 ∧
  ContDiffAt ℂ 1 s.c 0 ∧ ContDiffAt ℂ 1 s.e 0 ∧ s.a 0 ≠ s.c 0

theorem regular.smooth {s : Sums} (h : s.regular) :
    ContDiffAt ℂ 1 s.remTerm 0 := by
  obtain ⟨a,b,c,e,_⟩ := h
  exact (contDiffAt_const.mul ((a.mul b).sub (c.mul e))).add
    (contDiffAt_fst.mul (a.sub c))

theorem regular.near {s : Sums} (h : s.regular) :
    ∀ᶠ p in 𝓝 0, s.a p ≠ s.c p := by
  have he := (h.1.continuousAt.sub h.2.2.1.continuousAt).eventually_ne
    (sub_ne_zero.mpr h.2.2.2.2)
  exact he.mono fun _ h' => sub_ne_zero.mp h'

theorem simultaneous {s u : Sums} {P : Params → Prop} (hs : s.regular) (hu : u.regular)
    (hp : ∀ᶠ p in 𝓝 0, P p ∧ s.b p - s.e p = p.2.1 ∧ u.b p - u.e p = p.2.2) :
    ∃ p, P p ∧ p.1 ≠ 0 ∧ (∀ R, s.eqs p R → R = 0) ∧ (∀ R, u.eqs p R → R = 0) := by
  obtain ⟨p,⟨⟨hP,hx,hy⟩,h₁,h₂⟩,ht,hs',hu'⟩ :=
    small_solution hs.smooth hu.smooth (hp.and (hs.near.and hu.near))
  exact ⟨p,hP,ht,fun _ he => vanishing he ht h₁ (by rw [hx]; exact hs'),
    fun _ he => vanishing he ht h₂ (by rw [hy]; exact hu')⟩

#print axioms simultaneous
end Sums
end RegularDissection.EvenAngles
