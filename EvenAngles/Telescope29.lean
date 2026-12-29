import EvenAngles.CountArc29

noncomputable section
namespace RegThree.Angular
open Filter Topology Set Finset

theorem telescope {f L R : ℝ → ℤ} {S : Finset ℝ} {a b : ℝ} (hab : a ≤ b)
    (hL : ∀ t, ∀ᶠ s in 𝓝[<] t, f s = L t) (hR : ∀ t, ∀ᶠ s in 𝓝[>] t, f s = R t)
    (hi : ∀ t ∈ S, t ∈ Ioc a b) (hc : ∀ t ∈ Ioc a b, t ∉ S → R t - L t = 0)
    (hp : R a = R b) : ∑ i ∈ S, (R i - L i) = 0 := by
  let J := fun i => R i - L i
  let H := fun t => R t - countTo S J t
  have hcont : ContinuousOn H (Icc a b) := by
    intro t ht
    have hge : ∀ᶠ s in 𝓝[≥] t, H s = H t := by
      have hg : ∀ᶠ s in 𝓝[>] t, H s = H t := by
        filter_upwards [side_limit isOpen_Ioi hR (hR t),count_after S J t] with s hs he
        exact congrArg₂ (·-·) hs he
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [eventually_nhdsWithin_iff.mp hg] with s hs hst
      exact (mem_Ici.mp hst).eq_or_lt.elim (fun he => by rw [he]) (fun he => hs he)
    have ev : ∀ᶠ s in 𝓝[Icc a b] t, H s = H t := by
      rcases ht.1.eq_or_lt with rfl|ha
      · exact hge.filter_mono (nhdsWithin_mono _ Set.Icc_subset_Ici_self)
      have hlt : ∀ᶠ s in 𝓝[<] t, H s = H t := by
        filter_upwards [side_limit isOpen_Iio hR (hL t),count_before S J t (hc t ⟨ha,ht.2⟩)]
          with s hs he
        unfold H
        rw [hs,← he]
        unfold J
        abel
      have h : ∀ᶠ s in 𝓝 t, H s = H t := by
        rw [← nhdsLT_sup_nhdsGE t]
        exact eventually_sup.mpr ⟨hlt,hge⟩
      exact h.filter_mono nhdsWithin_le_nhds
    exact tendsto_const_nhds.congr' (ev.mono (fun _ h => h.symm))
  have he : H a = H b := (isPreconnected_Icc.image H hcont).subsingleton
    (mem_image_of_mem _ (left_mem_Icc.mpr hab)) (mem_image_of_mem _ (right_mem_Icc.mpr hab))
  have ha : countTo S J a = 0 := sum_eq_zero fun i hi' => ite_eq_right (hi i hi').1.not_ge
  have hb : countTo S J b = ∑ i ∈ S, J i :=
    sum_congr rfl fun i hi' => ite_eq_left (hi i hi').2
  unfold H at he
  rw [ha,hb,hp,sub_zero] at he
  exact sub_eq_self.mp he.symm

#print axioms telescope
end RegThree.Angular
