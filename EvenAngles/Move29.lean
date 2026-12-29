import EvenAngles.Actual29

/- Postcomposing every placement with the same reflection negates
   the signed angle. Reversing the order of the two labels restores it. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Pentagon Set
open scoped ComplexConjugate
variable {n k d : ℕ} {P T : Set Plane} {f : Fin k → Plane ≃ᵢ Plane} {θ : ℝ}

theorem relative_move (g : Plane ≃ᵢ Plane) (h : relative f θ) :
    relative (fun i => (f i).trans g) θ := by
  obtain ⟨p⟩ := Placement.exists_of_iso g
  obtain ⟨i,j,hij⟩ := h
  let Z := complexToPlane.symm
  let w := (Circle.exp θ : ℂ)
  have rot (x : Plane) : Z (linearRotate θ x) = w * Z x := by
    simp only [Z,w,linearRotate,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply,rotation_apply]
  have a (x : Plane) : Z (g x - g 0) =
      (p.u:ℂ) * (if p.rev then conj (Z x) else Z x) := by
    simpa only [Z,LinearIsometryEquiv.apply_symm_apply] using p.act (complexToPlane.symm x)
  have b (l : Fin k) (x : Plane) : Z (g (f l x) - g (f l 0)) =
      (p.u:ℂ) * (if p.rev then conj (Z (f l x - f l 0)) else Z (f l x - f l 0)) := by
    rw [← sub_sub_sub_cancel_right _ _ (g 0),map_sub,a,a,map_sub]
    split <;> simp only [map_sub,mul_sub]
  cases hv : p.rev
  · refine ⟨i,j,fun x => Z.injective ?_⟩
    simp only [IsometryEquiv.trans_apply,rot,b,hv,Bool.false_eq_true,ite_false,hij]
    ring
  · refine ⟨j,i,fun x => Z.injective ?_⟩
    simp only [IsometryEquiv.trans_apply,rot,b,hv,ite_true,hij,map_mul]
    have hw : w * conj w = 1 := by
      rw [← Complex.inv_eq_conj (show ‖w‖=1 from Circle.norm_coe _),
        mul_inv_cancel₀ (show w≠0 from Circle.coe_ne_zero _)]
    linear_combination -(p.u:ℂ) * conj (Z (f i x - f i 0)) * hw

theorem move (h : Dissects T P f) (g : Plane ≃ᵢ Plane) :
    Dissects (g '' T) P (fun i => (f i).trans g) := by
  have e (i : Fin k) : (f i).trans g '' P = g '' (f i '' P) := (image_image g (f i) P).symm
  refine ⟨h.1,?_,?_⟩
  · simp_rw [e]
    rw [← image_iUnion,h.2.1]
  · intro i j hij
    rw [e,e,← RegThree.iso_int g,← RegThree.iso_int g,disjoint_image_iff g.injective]
    exact h.2.2 hij

#print axioms relative_move
end RegularDissection.EvenAngles
