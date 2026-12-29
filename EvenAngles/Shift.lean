import EvenAngles.Seed

/- Both determinants have the same two free columns. The same
   perturbation is used to add an index and to solve the equations. -/
noncomputable section
namespace RegularDissection.EvenAngles
open Finset Filter Topology
variable {ι : Type} [DecidableEq ι] {s : Finset ι} {β w : ι → ℂ} {i j : ι}

def shift (β w : ι → ℂ) (i j : ι) (x y : ℂ) (k : ι) :=
  w k + (if k=i then (β j*x - y)/(β j-β i) else 0) +
    (if k=j then (y - β i*x)/(β j-β i) else 0)

@[simp] theorem shift_zero (β w : ι → ℂ) (i j k : ι) :
    shift β w i j 0 0 k = w k := by simp [shift]

theorem shift_sum (h : Seed s β w) (hi : i ∈ s) (hj : j ∈ s)
    (d : β j ≠ β i) (x y : ℂ) :
    ∑ k ∈ s, shift β w i j x y k = x ∧
    ∑ k ∈ s, β k * shift β w i j x y k = y := by
  have hd := sub_ne_zero.mpr d
  constructor
  · simp only [shift,sum_add_distrib,sum_ite_eq',hi,hj,ite_true,h.zero,zero_add]
    field_simp
    ring
  · simp only [shift,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',hi,hj,ite_true,
      h.zero',zero_add]
    field_simp
    ring

theorem shift_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E → ℂ} (hx : ContDiffAt ℂ 1 x 0) (hy : ContDiffAt ℂ 1 y 0)
    (β w : ι → ℂ) (i j k : ι) :
    ContDiffAt ℂ 1 (fun p => shift β w i j (x p) (y p) k) 0 := by
  unfold shift
  simp only [div_eq_mul_inv]
  split_ifs <;> fun_prop

#print axioms shift_sum
#print axioms shift_smooth
end RegularDissection.EvenAngles
