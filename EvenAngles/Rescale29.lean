import EvenAngles.Actual29

/- Adapt the scale argument of RegularPolygon/Similarity.lean while
   retaining the original list of motions
   and its relative rotations. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Pentagon Set
open scoped ComplexConjugate
variable {n k d : ℕ} {P T : Set Plane} {f : Fin k → Plane ≃ᵢ Plane} {θ : ℝ}

open OddFour (Polygonal)

private theorem polygonal_image {P : Set Plane} (hp : Polygonal P) (s : Plane ≃ₗ[ℝ] Plane) :
    Polygonal (s '' P) := by
  let h := s.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨L,hL,hl,rfl⟩ := hp
  have hull (l : List Plane) :
      convexHull ℝ {x | x ∈ l.map s} = h '' convexHull ℝ {x | x ∈ l} := by
    have e : {x | x ∈ l.map s} = s '' {x | x ∈ l} := by ext; simp
    rw [e]
    exact (s.toLinearMap.image_convexHull _).symm
  refine ⟨L.map (List.map s), by simpa using hL, ?_, ?_⟩
  · intro q hq
    obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hn,hc,ho⟩ := hl l hi
    rw [hull,← h.image_interior]
    exact ⟨by simpa using hn, h.isClosedMap _ hc, ho.image _⟩
  · change h '' _ = _
    simp only [image_iUnion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨l,hl,hx⟩
      exact ⟨l.map s,List.mem_map_of_mem hl,by rwa [hull]⟩
    · rintro ⟨q,hq,hx⟩
      obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hq
      exact ⟨l,hi,by rwa [← hull]⟩

theorem rescale (h : Dissects T P f) (r : ℝ) (hr : 0<r) :
    ∃ (Q : Set Plane) (b : Fin k → Plane ≃ᵢ Plane),
      Dissects ((fun x => r • x) '' T) Q b ∧ ∀ θ, relative f θ → relative b θ := by
  let s := LinearEquiv.smulOfNeZero ℝ Plane r hr.ne'
  let u := s.toContinuousLinearEquiv.toHomeomorph
  have scaled (x y : Plane) : dist (s x) (s y) = ‖r‖ * dist x y := by
    change dist (r • x) (r • y) = _
    rw [dist_eq_norm,← smul_sub,norm_smul,dist_eq_norm]
  let b (i : Fin k) : Plane ≃ᵢ Plane :=
    ⟨s.symm.toEquiv.trans ((f i).toEquiv.trans s.toEquiv), Isometry.of_dist_eq (by
      intro x y
      obtain ⟨p,rfl⟩ := s.surjective x
      obtain ⟨q,rfl⟩ := s.surjective y
      change dist (s (f i (s.symm (s p)))) (s (f i (s.symm (s q)))) = _
      rw [s.symm_apply_apply,s.symm_apply_apply,scaled,(f i).dist_eq,scaled])⟩
  have part (i : Fin k) : b i '' (s '' P) = u '' (f i '' P) := by
    rw [image_image,image_image]
    exact image_congr (fun x _ => congrArg (fun z => u (f i z)) (s.symm_apply_apply x))
  refine ⟨s '' P,b,⟨polygonal_image h.1 s,?_,?_⟩,?_⟩
  · change _ = u '' T
    simp_rw [part]
    rw [← image_iUnion,h.2.1]
  · intro i j hij
    rw [part,part,← u.image_interior,← u.image_interior]
    exact disjoint_image_of_injective u.injective (h.2.2 hij)
  rintro θ ⟨i,j,hij⟩
  refine ⟨i,j,fun x => ?_⟩
  have e (l : Fin k) : b l x - b l 0 = r • (f l (s.symm x) - f l 0) := by
    change s (f l (s.symm x)) - s (f l (s.symm 0)) = _
    rw [map_zero,← map_sub]
    rfl
  rw [e,e,hij,map_smul]

#print axioms rescale
end RegularDissection.EvenAngles
