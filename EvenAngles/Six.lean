import EvenAngles.Cancel

/- In the mixed case no moment-to-area formula for an arbitrary
   polygonal tile is required. The full frame has a nonzero moment.
   The two constant translations vanish by telescoping around closed
   boundaries at t=1. -/
noncomputable section
namespace RegularDissection.EvenAngles
open scoped ComplexConjugate

def mixed_moments : Prop :=
  ∃ E F : ℂ → ℂ, ContinuousAt E 1 ∧ ContinuousAt F 1 ∧
    (∀ t, t ≠ 0 → (1+2*t)*E t + (1+2)*F t = (1+2)*E t + (1+2*t⁻¹)*F t) ∧
    (1+2)*E 1 + (1+2)*F 1 ≠ 0

theorem mixed_moments.impossible (h : mixed_moments) : False := by
  obtain ⟨E,F,he,hf,hv,ht⟩ := h
  apply ht
  linear_combination 3 * opposite he hf hv

/-- Same orientation. Normalise all sums by the side length.
    Right sides may depend on the parameter. -/
def same_rows (x y : ℂ) (R : ℂ → ℂ) : Prop :=
  ∃ E F : ℂ → ℂ, ContinuousAt E 1 ∧ ContinuousAt F 1 ∧
    ∀ t, t ≠ 0 → (1 + 2*(t*x + y))*E t + F t = R t ∧
      E t + (1+2*((t*x)⁻¹+y⁻¹))*F t = R t

theorem same_rows.zero {x y : ℂ} {R : ℂ → ℂ} (h : same_rows x y R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : factor x y = 0) : R 1 = 0 := by
  obtain ⟨E,F,he,hf,hv⟩ := h
  have h₀ := cancel_pair hx hy (σ:=1) (by norm_num) he hf (fun t ht => by
    obtain ⟨h₁,h₂⟩ := hv t ht
    linear_combination (h₁ - h₂)/2)
  obtain ⟨h₁,_⟩ := hv 1 one_ne_zero
  unfold factor at hxy
  linear_combination -h₁ - h₀ + E 1*hxy

def same_edge (a b c p : ℂ) : Prop :=
  ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
    ∃ W W' : ℂ → ℂ, W 1 + W' 1 = 1 ∧
      same_rows x y (fun t => p - c*W t - conj c*W' t) ∧
      same_rows (a*x) (b*y) (fun t => conj p - conj c*W t - c*W' t)

theorem same_edge.projected {a b c p : ℂ} (h : same_edge a b c p) (ha : a ≠ 0) (hb : b ≠ 0)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₀ : factor x y = 0) (h₁ : factor (a*x) (b*y) = 0) :
    p+conj p=c+conj c := by
  obtain ⟨W,W',hw,e,f⟩ := h x y hx hy
  have he := e.zero hx hy h₀
  have hf := f.zero (mul_ne_zero ha hx) (mul_ne_zero hb hy) h₁
  linear_combination he + hf + (c+conj c)*hw

def same_moments : Prop :=
  ∃ a b c p q : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ b ≠ 1 ∧ p + conj p ≠ q + conj q ∧
    same_edge a b c p ∧ same_edge a b c q

theorem same_moments.impossible (h : same_moments) : False := by
  obtain ⟨a,b,_,_,_,ha,hb,ha',hb',hn,hp,hq⟩ := h
  obtain ⟨x,y,hx,hy,h₀,h₁⟩ := both_factors ha hb ha' hb'
  exact hn ((hp.projected ha hb hx hy h₀ h₁).trans (hq.projected ha hb hx hy h₀ h₁).symm)

#print axioms mixed_moments.impossible
#print axioms same_moments.impossible
end RegularDissection.EvenAngles
