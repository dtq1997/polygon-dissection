import EvenAngles.Pair
import EvenAngles.Actual29

/- Keep both witnesses provided by the outer-frame argument. The same
   prototype point goes to the centre and another to a vertex in each
   of two placements. The two vertices need not coincide. -/
noncomputable section
namespace RegularDissection.EvenAngles
open RegThree Set
variable {n k : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}

theorem meeting (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 2≤k) :
    ∃ i j, i≠j ∧ ∃ c z : Plane, f i c = 0 ∧ f j c = 0 ∧
      coords (f i z)^n = 1 ∧ coords (f j z)^n = 1 := by
  obtain ⟨u,rfl⟩ : ∃ u, k=u+2 := ⟨k-2,by omega⟩
  have hp : RegThree.Polygonal P := h.1
  have he : (⋃ i, f i '' P)=RegThree.polygon n := h.2.1
  let g := fun i => (coords.symm.trans (f i)).trans coords
  have hg (i) : g i '' (coords '' P) = coords '' (f i '' P) := by simp [g,image_image]
  let L : RegThree.Many n u :=
    ⟨_,g,hp.transfer.1,hp.transfer.2,
      by simp_rw [hg]; rw [← image_iUnion,he,coords_polygon (by omega)],
      fun i j hi => by
        dsimp only
        rw [hg,hg,← iso_int coords,← iso_int coords,disjoint_image_iff coords.injective]
        exact h.2.2 hi⟩
  have bad := Many.force n hn L
  unfold Many.Separate at bad
  push Not at bad
  obtain ⟨i,j,z,_,hc,vi,vj,ne⟩ := bad
  have zero (l) : f l (coords.symm (L.center l)) = 0 := by
    apply coords.injective
    exact ((L.f l).apply_symm_apply 0).trans (show (0:ℂ) = coords 0 by
      change (0:ℂ) = Pentagon.complexToPlane.symm 0
      rw [map_zero])
  refine ⟨i,j,ne,coords.symm (L.center i),coords.symm z,zero i,by rw [hc]; exact zero j,?_,?_⟩
  · exact (show (L.f i z)^n = (1:ℂ)^n from vi).trans (one_pow _)
  · exact (show (L.f j z)^n = (1:ℂ)^n from vj).trans (one_pow _)

#print axioms meeting
end RegularDissection.EvenAngles
