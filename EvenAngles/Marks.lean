import EvenAngles.Add

/- Adapted from the verified RegThree files of the regular triangle-division project.
   Only the layout-dependent declarations are generalized to any number of copies. -/
noncomputable section
variable {copies : ℕ}
namespace RegThree
open Set Complex

structure Many (n copies : ℕ) where
  P : Set ℂ
  f : Fin (copies + 2) → Iso
  shape : Region P
  thick : (interior P).Nonempty
  cover : (⋃ i, f i '' P) = frame n 1
  apart : Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

namespace Many
variable {n : ℕ} (L : Many n copies)

def part (i : Fin (copies + 2)) := L.f i '' L.P

def center (i : Fin (copies + 2)) := (L.f i).symm 0

theorem region (i) : Region (L.part i) := L.shape.image _

theorem sub (i) : L.part i ⊆ frame n 1 := L.cover ▸ subset_iUnion (fun j => L.part j) i

include L in
theorem full : (interior (frame n 1)).Nonempty :=
  (show (interior (L.part 0)).Nonempty by rw [part,← iso_int]; exact L.thick.image _).mono
    (interior_mono (L.sub _))

theorem covered {w} (hw : w ∈ frame n 1) : ∃ i, w ∈ L.part i := by
  rw [← L.cover] at hw; exact mem_iUnion.mp hw
def rel (i j : Fin (copies + 2)) : Iso := (L.f i).symm.trans (L.f j)

theorem rel_part (i j) : L.rel i j '' L.part i = L.part j := by
  simp [rel,part,image_image]

def Separate : Prop := ∀ (i j : Fin (copies + 2)) (z : ℂ), z ∈ L.P → L.center i = L.center j →
  L.f i z ∈ crown n 1 → L.f j z ∈ crown n 1 → i = j

end Many
end RegThree
namespace RegThree
open Set Complex Filter Topology
open scoped ComplexConjugate

variable {n : ℕ} {x y d p : ℂ}
namespace Many
variable (L : Many n copies) (i : Fin (copies + 2))

def stance : Stance (L.f i) :=
  let h := iso_form (L.f i).symm
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec⟩

def base : ℂ := (L.stance i).u

def radius (z : ℂ) := z-L.center i

def sense (b : Bool) : Bool := if (L.stance i).rev then !b else b

theorem base_norm : ‖L.base i‖ = 1 := Circle.norm_coe _

theorem base_ne : L.base i ≠ 0 := Circle.coe_ne_zero _

theorem sense_inj : Function.Injective (L.sense i) := by
  unfold sense; cases (L.stance i).rev <;> simp [Function.Injective]

theorem radius_pull (z : ℂ) : L.radius i ((L.f i).symm z) =
    L.base i * (if (L.stance i).rev then conj z else z) := by
  unfold radius center base; rw [(L.stance i).act z,add_sub_cancel_left]

theorem back_frame : (L.f i).symm '' frame n 1 = shift (L.center i) (frame n (L.base i)) := by
  have he : (L.f i).symm '' frame n 1 =
      shift (L.center i) (turn (L.stance i).u (reflect (L.stance i).rev (frame n 1))) := by
    have h := (L.stance i).act
    cases hrev : (L.stance i).rev <;> rw [hrev] at h <;>
      simp only [shift,turn,reflect,flip,image_image,Bool.false_eq_true,ite_true,ite_false] <;>
      exact congrArg (fun f => f '' frame n 1) (funext h)
  rw [he]; simp [reflect,turn_frame,base]

theorem sub_back : L.P ⊆ shift (L.center i) (frame n (L.base i)) := by
  rw [← L.back_frame]
  exact fun p hp => ⟨_,L.sub i ⟨p,hp,rfl⟩,(L.f i).symm_apply_apply _⟩

theorem radius_mem (hx : L.f i p ∈ crown n 1) : L.radius i p ∈ crown n (L.base i) := by
  have he : L.radius i p = _ := (congrArg (L.radius i) ((L.f i).symm_apply_apply p)).symm.trans
    (L.radius_pull i (L.f i p))
  change (L.radius i p)^n = _
  have h' : (L.f i p)^n = 1 := Eq.trans hx (one_pow _)
  rw [he,mul_pow]; split <;> simp [← map_pow,h']

def pullDir (L : Many n copies) (i : Fin (copies + 2)) (d : ℂ) :=
  L.base i * (if (L.stance i).rev then conj d else d)

theorem pull_add (L : Many n copies) (i) (z d : ℂ) (a : ℝ) :
    (L.f i).symm (z + a • d) = (L.f i).symm z + a • L.pullDir i d := by
  rw [(L.stance i).act (z + _),(L.stance i).act z]
  unfold pullDir base
  cases (L.stance i).rev <;> simp [real_smul,mul_add,add_assoc,mul_left_comm]

theorem pull_out (L : Many n copies) (i) (b : Bool) (x : ℂ) :
    L.pullDir i (out n b x) = out n (L.sense i b) (L.pullDir i x) := by
  unfold pullDir sense out adj
  cases (L.stance i).rev <;> cases b <;> simp [conj_root,mul_sub,mul_assoc]

theorem pull_adj (L : Many n copies) (i) (b : Bool) (x : ℂ) :
    L.pullDir i (adj n b x) = adj n (L.sense i b) (L.pullDir i x) := by
  unfold pullDir sense adj
  cases (L.stance i).rev <;> cases b <;> simp [conj_root,mul_assoc]

theorem pull_ray (b : Bool) (z : ℂ) (a : ℝ) :
    (L.f i).symm (z + a • out n b z) = (L.f i).symm z + a •
      out n (L.sense i b) (L.radius i ((L.f i).symm z)) := by
  rw [L.pull_add,L.pull_out,L.radius_pull]; rfl

structure Contact (p : ℂ) : Prop where
  mem : p ∈ L.P
  corner : L.f i p ∈ crown n 1

theorem Contact.rad {L : Many n copies} {i} (h : L.Contact i p) : L.radius i p ∈ crown n (L.base i) :=
  L.radius_mem i h.corner

theorem Contact.unit {L : Many n copies} {i} (h : L.Contact i p) (hn : 0 < n) : ‖L.radius i p‖ = 1 :=
  crown_unit hn (L.base_norm i) h.rad

abbrev Corners (n : ℕ) := ↥(crown n 1)
abbrev Flag (n : ℕ) := Corners n × Bool

def pull (f : Flag n) := (L.f i).symm f.1.val

def Mark (f : Flag n) := L.Contact i (L.pull i f) ∧
  Ray L.P (L.pull i f) (out n (L.sense i f.2) (L.radius i (L.pull i f)))

include L in
theorem mark (hn : 0 < n) (f : Flag n) : ∃ i, L.Mark i f := by
  let z := f.1.val
  let d := out n f.2 z
  have hall : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ i, z + a • d ∈ L.part i := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin,h0.eventually_lt_const zero_lt_one] with a ha ha'
    exact L.covered ((convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ f.1.property)
      (subset_convexHull ℝ _ (adj_mem f.1.property hn f.2)) ⟨(mem_Ioi.mp ha).le,ha'.le⟩)
  obtain ⟨j,hj⟩ := frequently_exists.mp hall.frequently
  have hz := (L.region j).closed.mem_of_frequently_of_tendsto hj (tend_line z d)
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and_frequently hj).exists
  have hback (x : ℂ) (hx : x ∈ L.part j) : (L.f j).symm x ∈ L.P := by
    obtain ⟨w,hw,rfl⟩ := hx; rwa [IsometryEquiv.symm_apply_apply]
  refine ⟨j,⟨hback _ hz,?_⟩,hback _ hz,a,ha,?_⟩
  · rw [pull,IsometryEquiv.apply_symm_apply]; exact f.1.property
  · have h := hback _ ha'; rw [L.pull_ray] at h; exact h
end Many
end RegThree
namespace RegThree
open Complex Set
variable {n : ℕ} {x y p d v : ℂ} {b : Bool} {V : Set ℂ}
namespace Many
variable {L : Many n copies} {i j : Fin (copies + 2)}

theorem radius_in (h : p ∈ L.P) (i : Fin (copies + 2)) : L.radius i p ∈ frame n (L.base i) := by
  obtain ⟨w,hw,rfl⟩ := L.sub_back i h
  rwa [radius,add_sub_cancel_left]

theorem Contact.restrict (h : L.Contact i p) (hw : Wins b (frame n (L.base i)) (L.radius i p) d) :
    Wins b L.P p d := by
  have he : L.center i + L.radius i p = p := add_sub_cancel ..
  simpa only [he] using hw.shifted (L.center i) (L.sub_back i) (he.symm ▸ h.mem : L.center i + L.radius i p ∈ L.P)

private theorem Contact.wins (h : L.Contact i p) (hn : 5 ≤ n) (b : Bool) :
    Wins b L.P p (orient b (out n b (L.radius i p))) :=
  h.restrict (along_lane hn (L.base_ne i) h.rad b)

private theorem side_sign (hw : Wins b L.P p (orient b v)) (hr : Ray L.P p d) :
    if b then 0 ≤ (d/v).im else (d/v).im ≤ 0 := by
  have hh : 0 ≤ height (orient b v) d := by
    by_contra! he
    exact hw.no_down (show 0 < height (orient b v) (-d) by rwa [map_neg,neg_pos]) (by rwa [neg_neg])
  change if b then 0 ≤ height v d else height v d ≤ 0
  cases b <;> simpa only [orient,Bool.false_eq_true,ite_false,ite_true,height_neg,neg_nonneg] using hh

theorem mark_unique (hn : 5 ≤ n) (hs : L.Separate) (hi : L.Contact i p) (hj : L.Contact j p)
    (h1 : Ray L.P p (out n b (L.radius i p))) (h2 : Ray L.P p (out n b (L.radius j p))) : i = j := by
  have ha := side_sign (hi.wins hn b) h2
  have hb := side_sign (hj.wins hn b) h1
  have he : (out n b (L.radius j p)/out n b (L.radius i p)).im = 0 := by
    cases b
    · refine le_antisymm ha (le_of_not_gt fun h => ?_)
      rw [← inv_div,inv_im] at h
      simp only [Bool.false_eq_true,ite_false] at hb
      exact (div_nonneg (neg_nonneg.mpr hb) (normSq_nonneg _)).not_gt h
    · exact le_antisymm (le_of_not_gt fun h => (swap_div h).not_ge hb) ha
  rcases parallel_out hn (hi.unit (by omega)) (hj.unit (by omega)) he with he|he
  · apply hs i j p hi.mem _ hi.corner hj.corner
    simpa only [radius,sub_right_inj] using he
  · have hd := out_ne hn (crown_ne hi.rad (by omega) (L.base_ne i)) b
    rw [he,show out n b (-L.radius i p) = -out n b (L.radius i p) by
      unfold out adj; rw [neg_mul,neg_sub_neg,neg_sub]] at h2
    exact ((hi.wins hn b).no_back hd h2).elim
end Many
end RegThree
#print axioms RegThree.Many.mark
