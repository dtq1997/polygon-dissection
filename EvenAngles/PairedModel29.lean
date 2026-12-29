import EvenAngles.Pairs29

/- §5. Instantiate the boundary equation on the very same placements.
   The first piece in the new coordinates is our prototype. -/
noncomputable section
namespace RegularDissection.EvenAngles.Pairs
open RegThree RegThree.Boundary
open scoped ComplexConjugate
variable {n d k : ℕ} {f : Fin k → Plane ≃ᵢ Plane} (q : Pairs n d f) {P : Set Plane}

open Set
abbrev Label (d : ℕ) := Bool ⊕ (Fin d × Bool)

def copy (P : Set Plane) (l : Label d) := q.axis '' (f (q.e l) '' P)
def proto (P : Set Plane) := q.copy P (.inl false)

def rot (i : Fin d) : Circle := ⟨q.u i,by
  change q.u i ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  have e := congrArg norm (q.unit i)
  rw [norm_mul,Complex.norm_conj,norm_one] at e
  nlinarith [norm_nonneg (q.u i)]⟩

@[simp] theorem rot_coe (i : Fin d) : (q.rot i : ℂ) = q.u i := rfl

def rev (i : Fin d) := if i ∈ q.I then false else true
def spin (i : Fin d) := if i ∈ q.I then q.rot i else (q.rot i)⁻¹

def b : Label d → Bool
  | .inl c => c
  | .inr (i,_) => q.rev i
def mult : Label d → Circle
  | .inl _ => 1
  | .inr (i,ε) => if ε then -q.spin i else q.spin i
def tr : Label d → ℂ
  | .inl _ => 0
  | .inr (i,ε) => q.c i - (if ε then -1 else 1) * phase q.I i (q.u i * q.a i)

theorem act (l : Label d) (x : Plane) :
    q.axis (f (q.e l) x) = q.tr l + (q.mult l : ℂ) *
      (if q.b l then conj (q.axis (f (q.e (.inl false)) x)) else q.axis (f (q.e (.inl false)) x)) := by
  rcases l with (_|_)|⟨i,ε⟩
  · simp [b,tr,mult]
  · simp [b,tr,mult,q.first]
  rw [q.place]
  have e : ((q.rot i)⁻¹:Circle).val = conj (q.u i) := by
    change (↑((q.rot i)⁻¹) : ℂ) = conj (↑(q.rot i):ℂ)
    rw [Circle.coe_inv,Complex.inv_eq_conj (Circle.norm_coe _)]
  cases ε <;> by_cases hi : i ∈ q.I <;>
    simp [b,rev,mult,tr,spin,phase,hi,show (↑((q.rot i)⁻¹) : ℂ) = conj (q.u i) from e] <;> ring

theorem paired_model (h : Dissects (OddFour.polygon n) P f)
    (frame_eq : q.axis '' OddFour.polygon n = RegThree.frame n 1) :
    Nonempty (Model n (q.proto P) q.b q.mult q.tr) := by
  have hp := Polygonal.transfer (P:=P) h.1
  have reg (l : Label d) : Region (q.copy P l) := by
    simpa [copy,image_image] using hp.1.image ((coords.symm.trans (f (q.e l))).trans q.axis)
  have cov : (⋃ l, q.copy P l) = RegThree.frame n 1 := by
    unfold copy
    rw [← image_iUnion,← frame_eq]
    exact congrArg (q.axis '' ·) (h.reindex q.e).2.1
  refine ⟨q.copy P,reg _,reg,cov,?_,?_,?_⟩
  · intro i j hij
    rw [copy,copy,← iso_int q.axis,← iso_int q.axis,disjoint_image_iff q.axis.injective]
    exact h.2.2 (q.e.injective.ne hij)
  · let l : Label d := .inl false
    have inc : q.copy P l ⊆ RegThree.frame n 1 := by rw [← cov]; exact subset_iUnion (q.copy P) l
    apply Set.Nonempty.mono (interior_mono inc)
    rw [copy,← iso_int,← iso_int]
    exact ((show (interior P).Nonempty from by
      have he := hp.2
      rw [← iso_int] at he
      exact he.of_image).image _).image _
  intro l
  cases hb : q.b l <;>
    simp only [proto,copy,RegThree.shift,turn,reflect,RegThree.flip,image_image,Bool.false_eq_true,
      ite_false,ite_true] <;>
    exact congrArg (fun a => a '' P) (funext fun x => by
      simpa only [hb,Bool.false_eq_true,ite_false,ite_true] using q.act l x)

#print axioms paired_model
end RegularDissection.EvenAngles.Pairs
