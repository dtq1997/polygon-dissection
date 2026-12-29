import EvenAngles.Powers29

/- §4.3. A sharp dissection leaves exactly one unpaired term in each
   orientation. All other groups are pairs of opposite multipliers. -/
noncomputable section
namespace RegularDissection.EvenAngles.Placement
open Pentagon Finset Series
open scoped ComplexConjugate
variable {n k d : ℕ} {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane}
  {θ : Fin d → ℝ} (p : ∀ i, Placement (f i)) (s : Scale)

abbrev degree := s.L ∘ arg p
abbrev multiplier (i : Fin k) := ((p i).u:ℂ)

structure Top (n : ℕ) (θ : Fin d → ℝ) : Prop where
  groups : Support.Sharp (positive p) (degree p s) (multiplier p) (s.L ∘ θ)
  one : (Support.live (positive p) (degree p s) (multiplier p)).card = 1
  match_n : factor p s.L n (positive p)ᶜ =
    Series.flip (starRingEnd ℂ) (factor p s.L n (positive p))

theorem top (h : Dissects (OddFour.polygon n) P f) (hn : 5≤n) (ho : Odd n) (hk : 6≤k)
    (hd : k=2*(d+1)) (hr : ∀ i, relative f (θ i)) (hi : independent θ) :
    Top p s n θ := by
  have ne := nonzero_first p s h hn hk hd hr hi
  have prod := (actual_zero p s h hn (by omega)).homogeneous ne
  simp only [factor,pow_one] at prod
  have eq := to_product _ _ _ prod
  have data := sharp_data p s hd hr hi (fun i => Circle.coe_ne_zero _)
    (fun _ H => (map_ne_zero (starRingEnd ℂ)).mpr H) eq
  have hu (i) : ‖multiplier p i‖ = 1 := Circle.norm_coe _
  have mv := data.transfer ho hu eq
  obtain ⟨z,hz,X,Y,e⟩ := actual_nth p s h hn ho (by omega)
  have u (x) (hx : x ∈ Support.live (positive p) (degree p s) (multiplier p)) :
      ‖Support.weight (positive p) (degree p s) (multiplier p) x ^ n‖ = 1 := by
    rw [norm_pow,data.unit_weight hu x hx,one_pow]
  obtain ⟨one,match_n⟩ := e.only_one hz mv data.active
    (a:=fun x => Support.weight (positive p) (degree p s) (multiplier p) x ^ n)
    (data.pow_terms ho) u
  exact ⟨data,one,match_n⟩

#print axioms top
end RegularDissection.EvenAngles.Placement
