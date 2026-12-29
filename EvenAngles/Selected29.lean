import EvenAngles.Orbit29
import EvenAngles.Terms29

/- Only index zero lies on an outer edge direction, including after
   reversal. Oddness leaves one just at that index. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}
open Finset Function
variable {z : Fin d → ℂ} {g h : Circle → ℂ}

def mid (n j : ℕ) := (root n^(j+1) + root n^j)/2

theorem outside (hn : 5≤n) (j m : ℕ) {v : Fin d → ℤ} (hv : v ≠ 0) :
    outer n j m (q.U v)⁻¹ = 0 := by
  have bad : ((↑((q.U v)⁻¹):ℂ)^n)^2 ≠ 1 := by
    intro h
    apply hv
    apply q.free _ (n*2) (by omega)
    rw [Circle.coe_inv,q.U_val,inv_pow,inv_pow,inv_eq_one] at h
    rw [pow_mul]
    exact h
  have a : (↑((q.U v)⁻¹):ℂ)^n ≠ 1 := fun e => bad (by rw [e,one_pow])
  have b : (- (↑((q.U v)⁻¹):ℂ))^n ≠ 1 := by
    intro e
    apply bad
    rw [← pow_mul,mul_comm,pow_mul,← neg_sq,← pow_mul,mul_comm,pow_mul,e,one_pow]
  rw [outer,indicator_eq,indicator_eq,Circle.coe_neg,ite_eq_right a,ite_eq_right b]
  simp

theorem selected (hn : 5≤n) (ho : Odd n) (j m : ℕ) (z : Fin d → ℂ) (a : Circle → ℂ) :
    q.eval z (fun y => a y * outer n j m y) =
      a 1 * ((root n^(j+1))^m - (root n^j)^m) := by
  unfold eval
  rw [finsum_eq_single _ 0 (fun v hv => by simp [q.outside hn _ _ hv])]
  simp [outer,indicator_eq,ho.neg_one_pow,show (-1:ℂ) ≠ 1 by norm_num]

theorem dir_eq (n j : ℕ) : rayDir n j = root n^(j+1) - root n^j := by
  rw [rayDir,dir,pow_succ,mul_sub,mul_one]

theorem selected_first (hn : 5≤n) (ho : Odd n) (j : ℕ) (z : Fin d → ℂ) :
    q.eval z (fun y => (y:ℂ) * (outer n j 1 y / rayDir n j)) = 1 := by
  simp_rw [show ∀ y : Circle, (y:ℂ) * (outer n j 1 y / rayDir n j) =
      (y:ℂ) / rayDir n j * outer n j 1 y by intro y; ring]
  rw [q.selected hn ho j 1 z (fun y => (y:ℂ) / rayDir n j),pow_one,pow_one,← dir_eq,
    Circle.coe_one,div_mul_cancel₀ _ (rayDir_ne hn j)]

theorem selected_second (hn : 5≤n) (ho : Odd n) (j : ℕ) (z : Fin d → ℂ) :
    q.eval z (fun y => outer n j 2 y / (2*rayDir n j)) = mid n j := by
  simp_rw [show ∀ y : Circle, outer n j 2 y / (2*rayDir n j) =
      (1 / (2*rayDir n j)) * outer n j 2 y by intro y; ring]
  rw [q.selected hn ho j 2 z (fun _ => 1 / (2*rayDir n j)),mid]
  have hd := rayDir_ne hn j
  field_simp
  rw [dir_eq]
  ring

#print axioms selected_second
end RegularDissection.EvenAngles.Pairs
