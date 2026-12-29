import EvenAngles.Angle29
import EvenAngles.Telescope29

/- Traverse (-π,π] once. Including the right endpoint only ensures
   that the direction at the branch cut is counted exactly once. -/
noncomputable section
namespace RegThree.Angular
open Set Filter Topology Complex
variable {C P : Set ℂ} {z d e : ℂ}


theorem sweep (hp : Region P) (hd : d ≠ 0) (z : ℂ) (S : Finset Circle)
    (hs : ∀ y : Circle, y ∉ S → tip P z (d/y) = 0) :
    ∑ y ∈ S, tip P z (d/y) = 0 := by
  classical
  obtain ⟨K,hf,hk,rfl⟩ := hp
  let A := fun (w : ℂ) (t : ℝ) => bit (reaches K z (arc w t))
  let L := fun (w : ℂ) (t : ℝ) => bit (Touch (⋃₀ K) z (arc w t) (arc w t * I))
  let R := fun (w : ℂ) (t : ℝ) => bit (Touch (⋃₀ K) z (arc w t) (-(arc w t * I)))
  let F := fun t => A d t + A (-d) t
  let B := fun t => L d t + L (-d) t
  let D := fun t => R d t + R (-d) t
  have hb (t : ℝ) : ∀ᶠ s in 𝓝[<] t, F s = B t := by
    filter_upwards [before (z:=z) hf hk hd t,before (z:=z) hf hk (neg_ne_zero.mpr hd) t]
      with s u v
    simp only [F,A,B,L,u,v]
  have ha (t : ℝ) : ∀ᶠ s in 𝓝[>] t, F s = D t := by
    filter_upwards [after (z:=z) hf hk hd t,after (z:=z) hf hk (neg_ne_zero.mpr hd) t]
      with s u v
    simp only [F,A,D,R,u,v]
  have he (t) : D t - B t = tip (⋃₀ K) z (d / (Circle.exp t:ℂ)) := by
    simp only [D,B,L,R,arc,neg_div,tip,jump]
    abel
  have per : D (-Real.pi) = D Real.pi := by
    have e : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
      rw [Circle.exp_eq_exp]
      exact ⟨-1,by push_cast; ring⟩
    simp only [D,R,arc,e]
  let g := fun y : Circle => arg (y:ℂ)
  have hg (y : Circle) : g y ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg _,arg_le_pi _⟩
  have hi (t) (ht : t ∈ S.image g) : t ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
    exact hg y
  have hc (t) (ht : t ∈ Ioc (-Real.pi) Real.pi) (hm : t ∉ S.image g) : D t - B t = 0 := by
    rw [he]
    exact hs _ fun h => hm (Finset.mem_image.mpr ⟨Circle.exp t,h,Circle.arg_exp ht.1 ht.2⟩)
  have tel := telescope (neg_le_self Real.pi_pos.le) hb ha hi hc per
  have inj : Function.Injective g := Function.LeftInverse.injective
    (g:=Circle.exp) (f:=g) (fun y => Circle.exp_arg y)
  rw [Finset.sum_image inj.injOn] at tel
  simpa only [he,g,Circle.exp_arg] using tel

#print axioms sweep
end RegThree.Angular
