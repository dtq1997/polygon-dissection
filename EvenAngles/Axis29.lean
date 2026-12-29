import EvenAngles.Normalized29
import EvenAngles.Meeting29

/- For odd n, rotate by an nth root of unity so that the reflection
   of the linear parts is conjugation. The frame stays exactly fixed.
   At this point no claim on the centres has been used. -/
noncomputable section
namespace RegularDissection.EvenAngles.Placement.Grouping
open Pentagon Series
open RegThree (coords)
open scoped ComplexConjugate
variable {k n d : ℕ} {f : Fin k → Plane ≃ᵢ Plane} {p : ∀ i, Placement (f i)}
    (r : Grouping p n d)

def axis (t : Circle) : Plane ≃ᵢ ℂ := coords.trans (rotation t).toIsometryEquiv

@[simp] theorem axis_apply (t : Circle) (x : Plane) : axis t x = (t:ℂ) * coords x := rfl

@[simp] theorem axis_zero (t : Circle) : axis t 0 = 0 := by
  have a : coords 0 = 0 := Pentagon.complexToPlane.symm.map_zero
  rw [axis_apply,a,mul_zero]

theorem axis_frame (t : Circle) (ht : t^n=1) (hn : 0<n) :
    axis t '' OddFour.polygon n = RegThree.frame n 1 := by
  change (fun x => (t:ℂ)*coords x) '' RegThree.polygon n = _
  rw [← Set.image_image (fun y : ℂ => (t:ℂ)*y) coords,RegThree.coords_polygon hn]
  exact RegThree.turn_symmetry ht

theorem choose_axis (ho : Odd n) :
    ∃ t : Circle, t^n = 1 ∧ t^2 * (r.base false * r.base true) = 1 := by
  let w := r.base false * r.base true
  have hw : w^n = 1 := r.torsion
  obtain ⟨l,hl⟩ := ho
  refine ⟨w^l,by rw [← pow_mul,mul_comm,pow_mul,hw,one_pow],?_⟩
  change (w^l)^2 * w = 1
  rw [← pow_mul,mul_comm l 2,← pow_succ,← hl,hw]

def oriented (b : Bool) (z : ℂ) := if b then conj z else z

theorem difference_formula (t : Circle) (i : Fin k) (x y : Plane) :
    axis t (f i x) - axis t (f i y) =
      ((t:ℂ) * (p i).u) * oriented (p i).rev (coords x - coords y) := by
  have v (z : Plane) : coords (f i z) = coords (f i 0) +
      ((p i).u:ℂ) * (if (p i).rev then conj (coords z) else coords z) := by
    simpa only [IsometryEquiv.symm_apply_apply] using coordinate p i (coords z)
  rw [axis_apply,axis_apply,v x,v y,oriented]
  split
  · rw [map_sub]; ring
  · ring

theorem aligned (t : Circle) (e : t^2 * (r.base false * r.base true) = 1)
    (i : Fin k) (x y : Plane) :
    axis t (f i x) - axis t (f i y) =
      oriented (p i).rev ((r.align i:ℂ) *
        (axis t (f (r.e (.inl false)) x) - axis t (f (r.e (.inl false)) y))) := by
  rw [difference_formula (p:=p),difference_formula (p:=p),r.first]
  change _ = oriented (p i).rev ((r.align i:ℂ) *
    (((t:ℂ) * r.base false) * (coords x - coords y)))
  have nz := Circle.coe_ne_zero (r.base false)
  have nu := Circle.coe_ne_zero (p i).u
  have nt := Circle.coe_ne_zero t
  unfold align oriented
  cases hi : (p i).rev
  · simp only [Bool.false_eq_true,ite_false,Circle.coe_div]
    field_simp
  have root : (t:ℂ)^2 * ((r.base false:ℂ) * r.base true) = 1 := by
    simpa only [Circle.coe_mul,Circle.coe_pow,Circle.coe_one] using
      congrArg (fun a : Circle => (a:ℂ)) e
  have inv : ((r.base true:ℂ) / (p i).u) * ((t:ℂ) * r.base false) =
        conj ((t:ℂ) * (p i).u) := by
    rw [← Complex.inv_eq_conj (by rw [norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul])]
    field_simp
    linear_combination root
  simp only [ite_true,Circle.coe_div]
  rw [← mul_assoc _ _ (coords x - coords y),inv,map_mul,starRingEnd_self_apply]

#print axioms choose_axis
#print axioms aligned
end RegularDissection.EvenAngles.Placement.Grouping
