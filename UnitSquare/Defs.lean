module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Unit squares in Euclidean three-space: basic definitions

* `E3` is Euclidean three-space.
* A *unit square* is given by a base point `x` and an ordered orthonormal pair `u, v`; its
  vertices are `x, x + u, x + v, x + u + v` (Figure 1 of the paper).
* `Mono c x u v`: the colouring `c` is constant on these four vertices.
* `Avoids c`: no unit square is monochromatic.
* `AvoidsAE c`: the monochromatic unit squares form a null set of poses.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- Euclidean three-space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The colouring `c` takes a single value on the four vertices `x, x + u, x + v, x + u + v`. -/
def Mono {α : Type*} (c : E3 → α) (x u v : E3) : Prop :=
  c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x

/-- The colouring `c` has no monochromatic unit square: for every base point `x` and every
ordered orthonormal pair `u, v`, the four vertices `x, x + u, x + v, x + u + v` do not all
receive the same colour. -/
def Avoids {α : Type*} (c : E3 → α) : Prop :=
  ∀ x u v : E3, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → ¬Mono c x u v

/-- `(u, v)` is the orthonormal pair obtained from `(a, b)` by the Gram–Schmidt process:
`u` is the unit vector along `a`, and `v` is the unit vector along the component of `b`
orthogonal to `a`.  For linearly independent `a, b` such a pair exists and is unique; for
linearly dependent `a, b` there is none. -/
def IsGramSchmidt (a b u v : E3) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ (∃ r : ℝ, 0 < r ∧ a = r • u) ∧
    ∃ s t : ℝ, 0 < t ∧ b = s • u + t • v

/-- The colouring `c` avoids almost every unit square: *the monochromatic unit squares have
measure zero in the space of poses*.

The paper measures poses `(x, R) ∈ ℝ³ × SO(3)` by Lebesgue measure times Haar measure.  We
parametrise poses by triples `(x, a, b) ∈ (ℝ³)³` with Lebesgue measure, the orientation being
the Gram–Schmidt orthonormalisation `(u, v)` of `(a, b)`.  Since Lebesgue measure on pairs
`(a, b)` is invariant under simultaneous rotations and Gram–Schmidt commutes with rotations,
the law of `(u, v)` is equivalent to the rotation-invariant measure on orthonormal pairs, so
the two notions of "null set of poses" agree. -/
def AvoidsAE {α : Type*} (c : E3 → α) : Prop :=
  ∀ᵐ p ∂(volume : Measure (E3 × E3 × E3)),
    ∀ u v : E3, IsGramSchmidt p.2.1 p.2.2 u v → ¬Mono c p.1 u v

/-- An avoiding colouring avoids almost every unit square. -/
theorem Avoids.avoidsAE {α : Type*} {c : E3 → α} (h : Avoids c) : AvoidsAE c :=
  Filter.Eventually.of_forall fun p u v hgs => h p.1 u v hgs.1 hgs.2.1 hgs.2.2.1

/-- Every unit square is the Gram–Schmidt square of its own sides. -/
theorem isGramSchmidt_self {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    IsGramSchmidt u v u v :=
  ⟨hu, hv, huv, ⟨1, one_pos, (one_smul ℝ u).symm⟩, 0, 1, one_pos, by simp⟩

/-- The Gram–Schmidt pair of `(a, b)` is unique, so `(x, a, b)` determines at most one unit
square. -/
theorem IsGramSchmidt.unique {a b u v u' v' : E3} (h : IsGramSchmidt a b u v)
    (h' : IsGramSchmidt a b u' v') : u = u' ∧ v = v' := by
  obtain ⟨hu, hv, huv, ⟨r, hr, ha⟩, s, t, ht, hb⟩ := h
  obtain ⟨hu', hv', huv', ⟨r', hr', ha'⟩, s', t', ht', hb'⟩ := h'
  have hrr : r = r' := by
    have h1 : ‖a‖ = r := by rw [ha, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
    have h2 : ‖a‖ = r' := by rw [ha', norm_smul, hu', mul_one, Real.norm_of_nonneg hr'.le]
    rw [← h1, h2]
  subst hrr
  have huu : u = u' := smul_right_injective E3 hr.ne' (ha.symm.trans ha')
  subst huu
  have hs : s = s' := by
    have h1 : ⟪u, b⟫_ℝ = s := by
      rw [hb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, huv]; ring
    have h2 : ⟪u, b⟫_ℝ = s' := by
      rw [hb', inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, huv']; ring
    rw [← h1, h2]
  subst hs
  have htv : t • v = t' • v' := add_left_cancel (hb.symm.trans hb')
  have htt : t = t' := by
    have h1 : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
    have h2 : ‖t' • v'‖ = t' := by rw [norm_smul, hv', mul_one, Real.norm_of_nonneg ht'.le]
    rw [← h1, htv, h2]
  subst htt
  exact ⟨rfl, smul_right_injective E3 ht.ne' htv⟩

/-- The spin `±1` of a colour. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

theorem spin_cases (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp [spin]

theorem spin_injective : Function.Injective spin := by
  intro a b h
  cases a <;> cases b <;> simp [spin] at h ⊢ <;> linarith

end UnitSquare
