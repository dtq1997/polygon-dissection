import RegThree.Regular
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Connected.TotallyDisconnected

/- Telescoping with arbitrary one-sided values at a finite set of
   jumps. Subtracting the cumulative jump gives a locally constant
   function on the entire closed interval. -/
noncomputable section
namespace RegThree.Angular
open Filter Topology Set Finset

variable {f L R : ℝ → ℤ} {S : Finset ℝ} {a b t : ℝ}

theorem side_limit {U : Set ℝ} (ho : IsOpen U)
    (hr : ∀ t, ∀ᶠ s in 𝓝[>] t, f s = R t) {v : ℤ}
    (h : ∀ᶠ s in 𝓝[U] t, f s = v) : ∀ᶠ s in 𝓝[U] t, R s = v := by
  have u := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with s hs hsu
  have hv := (hs.and (ho.eventually_mem hsu)).mono (fun _ h => h.1 h.2)
  obtain ⟨_,h₁,h₂⟩ := ((hr s).and (hv.filter_mono nhdsWithin_le_nhds)).exists
  exact h₁.symm.trans h₂

def countTo (S : Finset ℝ) (J : ℝ → ℤ) (t : ℝ) : ℤ :=
  ∑ i ∈ S, if i ≤ t then J i else 0

theorem count_after (S : Finset ℝ) (J : ℝ → ℤ) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, countTo S J s = countTo S J t := by
  have h : ∀ᶠ s in 𝓝[>] t, ∀ i ∈ S, (i ≤ s ↔ i ≤ t) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro i _
    by_cases hi : i ≤ t
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact iff_of_true (hi.trans (mem_Ioi.mp hs).le) hi
    filter_upwards [(Iio_mem_nhds (not_le.mp hi) : Iio i ∈ 𝓝 t) |> mem_nhdsWithin_of_mem_nhds]
      with s hs
    exact iff_of_false (not_le.mpr (mem_Iio.mp hs)) hi
  filter_upwards [h] with s hs
  exact sum_congr rfl fun i hi => by simp only [hs i hi]

theorem count_before (S : Finset ℝ) (J : ℝ → ℤ) (t : ℝ) (hh : t ∉ S → J t = 0) :
    ∀ᶠ s in 𝓝[<] t, countTo S J s + J t = countTo S J t := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ i ∈ S, (i ≤ s ↔ i < t) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro i _
    by_cases hi : i < t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hi)] with s hs
      exact iff_of_true (mem_Ioi.mp hs).le hi
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact iff_of_false (fun his => hi (lt_of_le_of_lt his hs)) hi
  have ht : ∑ i ∈ S, (if i = t then J i else 0) = J t := by
    by_cases hi : t ∈ S
    · simp [hi]
    · simp [hi,hh hi]
  filter_upwards [h] with s hs
  rw [countTo,countTo,← ht,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [hs i hi]
  rcases lt_trichotomy i t with he|rfl|he
  · simp [he,he.le,he.ne]
  · simp
  · simp [he.ne',he.not_ge,he.not_gt]

#print axioms count_before
end RegThree.Angular
