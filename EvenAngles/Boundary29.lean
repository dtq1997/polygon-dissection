/- Adapted from Libra, Hepta/Equation.lean, Apache-2.0.
   https://github.com/yingqi-z20/congruent-polygon-dissections/blob/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/heptagon5/formal/Hepta/Equation.lean
   Changes: use RegThree, a general finite dissection and every n ≥ 5, retain all translation terms.
   See LICENSE-Libra and NOTICE-Libra in this directory. -/
import EvenAngles.Actual29
import EvenAngles.TipMoments29
import EvenAngles.Add

noncomputable section
namespace RegThree.Boundary
open Set Complex Function AddMonoidAlgebra
open scoped ComplexConjugate

def viewIso (v : View) : Iso :=
  (if v.1 then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ).trans
    (rotation v.2).toIsometryEquiv

theorem viewIso_image (v : View) (P : Set ℂ) : viewIso v '' P = view v P := by
  rcases v with ⟨_|_,u⟩
  · rfl
  · exact (image_image (fun z : ℂ => (u:ℂ) * z) (starRingEnd ℂ) P).symm

theorem viewIso_frame (v : View) (n : ℕ) : viewIso v '' frame n 1 = frame n v.2 := by
  rw [viewIso_image]
  rcases v with ⟨_|_,u⟩ <;> simp [view, reflect, turn_frame]

variable {ι : Type*} {n : ℕ}

structure Model (n : ℕ) (P : Set ℂ) (b : ι → Bool) (u : ι → Circle) (t : ι → ℂ) where
  part : ι → Set ℂ
  shape : Region P
  reg : ∀ i, Region (part i)
  cov : (⋃ i, part i) = frame n 1
  dis : Pairwise fun i j => Disjoint (interior (part i)) (interior (part j))
  full : (interior (frame n 1)).Nonempty
  placed : ∀ i, part i = shift (t i) (turn (u i) (reflect (b i) P))

variable {P : Set ℂ} {b : ι → Bool} {u : ι → Circle} {t : ι → ℂ}

def ends (n j : ℕ) (P : Set ℂ) (v : View) := tips (view v P) (rayDir n j)

theorem equation [Fintype ι] (L : Model n P b u t) (hn : 5 ≤ n) (j : ℕ) (v : View) :
    (∑ i, X (vect v (t i)) * ends n j P (follow (b i) (u i) v)) =
      edge (root n) j * hit n v.2 0 + opp (root n) j * hit n (-v.2) 0 := by
  have hd := rayDir_ne hn j
  apply AddMonoidAlgebra.ext
  ext z
  have he := sum_tip_image L.reg L.cov L.dis (viewIso v) z hd
  rw [viewIso_frame] at he
  have ht := tip_frame (o := 0) hn (Circle.norm_coe v.2)
    (frame_body (by omega) L.full v.2) j z
  simp only [mul_zero,shift_zero,row] at ht
  rw [← ht,← he,coeff_sum,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [viewIso_image,L.placed i,view_step,tip_shift,shift_coeff,ends,
    (L.shape.viewed _).coeff hd]

end RegThree.Boundary

namespace RegularDissection.EvenAngles.Placement
open RegThree
open Set
open scoped ComplexConjugate

variable {k n : ℕ} {f : Fin k → Plane ≃ᵢ Plane} {P : Set Plane}
    (p : ∀ i, Placement (f i))

theorem coordinate (i : Fin k) (z : ℂ) :
    coords (f i (coords.symm z)) = coords (f i 0) +
      ((p i).u:ℂ) * (if (p i).rev then conj z else z) := by
  have e := (p i).act z
  rw [map_sub] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem model (h : Dissects (OddFour.polygon n) P f) (hn : 0 < n) (hk : 0 < k) :
    Nonempty (Boundary.Model n (coords '' P) (fun i => (p i).rev)
      (fun i => (p i).u) (fun i => coords (f i 0))) := by
  let g := fun i => (coords.symm.trans (f i)).trans coords
  have hg (i) : g i '' (coords '' P) = coords '' (f i '' P) := by simp [g,image_image]
  have cov : (⋃ i, g i '' (coords '' P)) = frame n 1 := by
    simp_rw [hg]
    rw [← image_iUnion,h.2.1]
    exact coords_polygon hn
  have hp := Polygonal.transfer (P:=P) h.1
  refine ⟨fun i => g i '' (coords '' P),hp.1,fun i => hp.1.image _,cov,?_,?_,?_⟩
  · intro i j hij
    rw [hg,hg,← iso_int coords,← iso_int coords,disjoint_image_iff coords.injective]
    exact h.2.2 hij
  · let i : Fin k := ⟨0,hk⟩
    have inc : g i '' (coords '' P) ⊆ frame n 1 := by rw [← cov]; exact subset_iUnion (fun j => g j '' (coords '' P)) i
    apply Set.Nonempty.mono (interior_mono inc)
    rw [← iso_int]
    exact hp.2.image _
  intro i
  generalize coords '' P = Q
  cases hb : (p i).rev <;> simp only [shift,turn,reflect,RegThree.flip,
    image_image,Bool.false_eq_true,ite_false,ite_true] <;>
    exact congrArg (fun a => a '' Q) (funext (fun z => by
      simpa only [g,IsometryEquiv.trans_apply,hb,Bool.false_eq_true,ite_false,ite_true]
        using coordinate p i z))

#print axioms model
#print axioms RegThree.Boundary.equation
end RegularDissection.EvenAngles.Placement
