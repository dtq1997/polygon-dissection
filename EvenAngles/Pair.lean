import EvenAngles.Force
import RegThree.Transfer
import RegularDissection.Basic

/- The two indices are indices of the original isometries.
   The symmetry follows from equality of the two inverse frames. -/
noncomputable section
open Set
namespace RegThree.Many
variable {n copies : ℕ}

theorem equal_frames (L : Many n copies) (hn : 5≤n) :
    ∃ i j, i≠j ∧ (L.f i).symm '' frame n 1 = (L.f j).symm '' frame n 1 := by
  have h := force n hn L
  unfold Separate at h
  push Not at h
  obtain ⟨i,j,x,_,hc,hi,hj,hne⟩ := h
  have hu : (x-L.center i)^n = (L.base i)^n := L.radius_mem i hi
  have hv : (x-L.center j)^n = (L.base j)^n := L.radius_mem j hj
  rw [hc] at hu
  refine ⟨i,j,hne,?_⟩
  rw [L.back_frame,L.back_frame,hc]
  unfold frame crown
  rw [hu.symm.trans hv]

end RegThree.Many

namespace RegularDissection
open RegThree (Plane coords)
private theorem image_test {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (S : Set X) (y : Y) : y ∈ e '' S ↔ e.symm y ∈ S := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [IsometryEquiv.symm_apply_apply]
  exact fun h => ⟨_,h,IsometryEquiv.apply_symm_apply ..⟩

theorem Dissects.symmetry_pair {n k : ℕ} {P : Set Plane} {f : Fin k → (Plane ≃ᵢ Plane)}
    (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (hk : 2≤k) :
    ∃ i j, i≠j ∧ ((f i).symm.trans (f j)) '' OddFour.polygon n = OddFour.polygon n := by
  obtain ⟨u,rfl⟩ : ∃ u, k=u+2 := ⟨k-2,by omega⟩
  have hp : RegThree.Polygonal P := h.1
  have he : (⋃ i, f i '' P)=RegThree.polygon n := h.2.1
  let g := fun i => (coords.symm.trans (f i)).trans coords
  have hg (i) : g i '' (coords '' P) = coords '' (f i '' P) := by simp [g,image_image]
  have hn' : 0<n := by omega
  let L : RegThree.Many n u :=
    ⟨_,g,hp.transfer.1,hp.transfer.2,
      by simp_rw [hg]; rw [← image_iUnion,he,RegThree.coords_polygon hn'],
      fun i j hi => by
        dsimp only
        rw [hg,hg,← RegThree.iso_int coords,← RegThree.iso_int coords,
          disjoint_image_iff coords.injective]
        exact h.2.2 hi⟩
  obtain ⟨i,j,hij,eq⟩ := L.equal_frames hn
  refine ⟨i,j,hij,?_⟩
  ext x
  have hmem (i) : coords ((f j).symm x) ∈ (L.f i).symm '' RegThree.frame n 1 ↔
      f i ((f j).symm x) ∈ OddFour.polygon n := by
    rw [← RegThree.coords_polygon hn']
    change _ ∈ (g i).symm '' _ ↔ _ ∈ RegThree.polygon n
    rw [image_test,image_test]
    simp [g]
  have ht := (hmem i).symm.trans ((show _ ↔ _ from by rw [eq]).trans (hmem j))
  rw [image_test]
  simpa using ht

end RegularDissection
#print axioms RegularDissection.Dissects.symmetry_pair
