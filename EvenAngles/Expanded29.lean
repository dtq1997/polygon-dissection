import EvenAngles.Main29

/- Read the result without any of the angle or dissection predicates
   in its hypotheses or conclusion. This file is downstream of the proof. -/
open Pentagon RegularDissection.EvenAngles

theorem expanded_rotation_bound {n k d : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    (hk : 6 ≤ k) (he : Even k)
    (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane)
    (P : Set Plane) (f : Fin k → Plane ≃ᵢ Plane)
    (pieces : ∃ polys : List (List Plane), polys ≠ [] ∧
      (∀ poly ∈ polys, 3 ≤ poly.length ∧
        IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
        (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
      P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly})
    (cover : (⋃ i, f i '' P) = (fun x => g (r • x)) '' OddFour.polygon n)
    (apart : ∀ ⦃i j⦄, i ≠ j →
      Disjoint (interior (f i '' P)) (interior (f j '' P)))
    (θ : Fin d → ℝ)
    (angles : ∀ m, ∃ i j : Fin k, ∀ x,
      f j x - f j 0 = linearRotate (θ m) (f i x - f i 0))
    (free : ∀ z : Fin d → ℤ, ∀ q : ℚ,
      (∑ i, (z i:ℝ) * θ i) = 2 * Real.pi * (q:ℝ) → z = 0) :
    d ≤ k / 2 - 2 :=
  imp_even_angles (n:=n) (T:=(fun x => g (r • x)) '' OddFour.polygon n)
    (P:=P) (f:=f) (θ:=θ) ⟨r,hr,g,rfl⟩ ⟨pieces,cover,apart⟩ hn ho hk he angles free

#check expanded_rotation_bound
#print OddFour.vertex
#print OddFour.polygon
#print IsRegular
#print RegularDissection.Dissects
#print relative
#print independent
#print sizes
#print angleRank
#check Placement.relative_iff
#check greatest_and_bound
#print axioms expanded_rotation_bound
#print axioms angleRank_le
