import EvenAngles.Balance
import EvenAngles.Pair

/- Keep the actual original isometries throughout the equality case.
   All offsets refer to the same prototype in the first placement. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Pentagon
open scoped ComplexConjugate

def phase (I : Finset (Fin d)) (i : Fin d) (z : ℂ) := if i ∈ I then z else conj z

structure Pairs (n d : ℕ) {k : ℕ} (f : Fin k → Plane ≃ᵢ Plane) where
  e : (Bool ⊕ (Fin d × Bool)) ≃ Fin k
  axis : Plane ≃ᵢ ℂ
  zero : axis 0 = 0
  frame : (fun z : ℂ => conj z) '' (axis '' OddFour.polygon n) = axis '' OddFour.polygon n
  first : ∀ x, axis (f (e (.inl true)) x) = conj (axis (f (e (.inl false)) x))
  I : Finset (Fin d)
  u : Fin d → ℂ
  a : Fin d → ℂ
  c : Fin d → ℂ
  unit : ∀ i, u i * conj (u i) = 1
  free : ∀ (v : Fin d → ℤ) (m : ℕ), 0<m → (∏ i, u i ^ v i)^m = 1 → v=0
  place : ∀ i b x, axis (f (e (.inr (i,b))) x) = c i + (if b then -1 else 1) *
    phase I i (u i * (axis (f (e (.inl false)) x) - a i))

namespace Pairs
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (r : Pairs n d f)

theorem separated : Function.Injective (fun i => (r.u i ^ 2)^3) := by
  intro i j e
  by_contra hn
  let v (l : Fin d) : ℤ := if l=i then 1 else if l=j then -1 else 0
  have hp : ∏ l, r.u l ^ v l = r.u i * (r.u j)⁻¹ := by
    rw [prod_eq_mul_of_mem i j (mem_univ _) (mem_univ _) hn]
    · simp [v,Ne.symm hn]
    · intro l _ hl
      simp [v,hl.1,hl.2]
  have hv : v=0 := by
    apply r.free v 6 (by decide)
    have hu := left_ne_zero_of_mul_eq_one (r.unit j)
    rw [hp,mul_pow,inv_pow]
    change (r.u i ^ 2)^3 = (r.u j ^ 2)^3 at e
    rw [← pow_mul,← pow_mul] at e
    rw [show r.u i ^ 6 = r.u j ^ 6 from e, mul_inv_cancel₀ (pow_ne_zero _ hu)]
  have he := congrFun hv i
  simp [v] at he

theorem unit_squared (i : Fin d) : r.u i ^ 2 * conj (r.u i ^ 2) = 1 := by
  rw [map_pow,← mul_pow,r.unit,one_pow]

theorem centred (hd : 2≤d) (h : balance r.a) : ∃ a, ∀ i, r.a i = a :=
  ⟨r.a ⟨0,by omega⟩, fun i => h.constant hd i _⟩

theorem inconsistent (hd : 3≤d) {a p q : ℂ} (hne : p + conj p ≠ q + conj q)
    (hp : edge r.I (fun i => r.u i ^ 2) a p) (hq : edge r.I (fun i => r.u i ^ 2) a q) :
    False := by
  exact two_edges.impossible (ι:=Fin d)
    ⟨r.I,_,a,p,q,r.unit_squared,r.separated,hne,hp,hq⟩ (by simpa using hd)

#print axioms separated
#print axioms centred
#print axioms inconsistent
end Pairs
end RegularDissection.EvenAngles
