module

public import UnitSquare.GadgetSpace
public import UnitSquare.TwoSphere
public import UnitSquare.Signs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Module

/-!
# Theorem 3 (the two-sphere inequality) from the spherical harmonic expansion

`UnitSquare.theorem3_of_expansion` is Theorem 3 of the paper, proved from one analytic input:
the expansion (2) of the correlation functions in Legendre polynomials (`HarmonicExpansion`,
which is Lemma 2 together with Step 3 of the proof).  Everything else in the proof is carried
out here: Step 2 (the three linear relations), and Steps 4–6 via `GramData.triple_bound`.
The expansion itself is proved in `UnitSquare/Expansion.lean` (`UnitSquare.harmonicExpansion`),
and `UnitSquare.theorem3` in `UnitSquare/Reduction.lean` is Theorem 3 with no hypothesis left.

## Random rotations

A Haar-random rotation `R` enters only through the frame `(R e₁, R e₂, R e₃)`.  We therefore
work with a probability measure `ρ` on triples of vectors which is concentrated on orthonormal
triples and invariant under all linear isometries (`IsHaarFrame`).  Such a measure exists
(`UnitSquare.isHaarFrame_haarFrame` in `UnitSquare/HaarFrameLaw.lean`) and is
unique: it is the law of `(R e₁, R e₂, R e₃)` for `R` Haar-distributed in `O(3)`.  Using `O(3)`
instead of `SO(3)` changes neither the law of the pair `(R e₁, R e₂)` nor the law of the vertex
set of a rotated inscribed square, so the statement below is the one in the paper.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- `ρ` is the law of the frame `(R e₁, R e₂, R e₃)` of a Haar-random orthogonal map `R`:
a probability measure on triples, concentrated on orthonormal triples and invariant under
every linear isometry of `ℝ³`. -/
structure IsHaarFrame (ρ : Measure (E3 × E3 × E3)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ρ
  isFrame : ∀ᵐ p ∂ρ, IsFrame p.1 p.2.1 p.2.2
  map_eq : ∀ R : E3 ≃ₗᵢ[ℝ] E3, ρ.map (fun p => (R p.1, R p.2.1, R p.2.2)) = ρ

/-- The vector `R a = a₀ u + a₁ v + a₂ w` with coordinates `a` in the frame `p = (u, v, w)`. -/
noncomputable abbrev frameVec (p : E3 × E3 × E3) (a : Coord) : E3 := fromCoord p.1 p.2.1 p.2.2 a

theorem measurable_frameVec (a : Coord) :
    Measurable fun p : E3 × E3 × E3 => frameVec p a := by
  unfold frameVec fromCoord; fun_prop

theorem frameVec_smul (p : E3 × E3 × E3) (k : ℝ) (a : Coord) :
    frameVec p (k • a) = k • frameVec p a := by
  simp only [frameVec, fromCoord, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

theorem dot_smul_smul (k : ℝ) (a b : Coord) : dot (k • a) (k • b) = k * k * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- **Lemma 2 and Step 3 of Theorem 3**, as a proposition.

Let `φ₁, φ₂` be measurable sign functions (only their values on the unit sphere matter; `φ₂` is
the sign function on the sphere of radius `√2`, read as a function of the unit direction).
Then there are positive semidefinite 2×2 matrices `G_l` with `∑ (G_l)₁₁ = ∑ (G_l)₂₂ = 1` such
that for all unit vectors `a, b` and `i, j ∈ {1, 2}`

  `∫ φ_i(R a) φ_j(R b) dR = ∑_l P_l(a · b) (G_l)_ij`.

In the paper `G_l` is the Gram matrix of the degree-`l` spherical harmonic components of
`φ₁, φ₂`, and the identity is the Funk–Hecke formula.  Proved as
`UnitSquare.harmonicExpansion` in `UnitSquare/Expansion.lean`.  -/
def HarmonicExpansion : Prop :=
  ∀ ρ : Measure (E3 × E3 × E3), IsHaarFrame ρ → ∀ φ₁ φ₂ : E3 → ℝ, Measurable φ₁ → Measurable φ₂ →
    (∀ y, IsSign (φ₁ y)) → (∀ y, IsSign (φ₂ y)) →
    ∃ G : GramData, ∀ a b : Coord, dot a a = 1 → dot b b = 1 →
      ∫ p, φ₁ (frameVec p a) * φ₁ (frameVec p b) ∂ρ = G.C11 (dot a b) ∧
      ∫ p, φ₁ (frameVec p a) * φ₂ (frameVec p b) ∂ρ = G.C12 (dot a b) ∧
      ∫ p, φ₂ (frameVec p a) * φ₂ (frameVec p b) ∂ρ = G.C22 (dot a b)

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_sign_mul [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, IsSign (f x)) (hg1 : ∀ x, IsSign (g x)) :
    Integrable (fun x => f x * g x) μ := by
  refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : |f x| = 1 := by rcases hf1 x with h | h <;> rw [h] <;> simp
  have h2 : |g x| = 1 := by rcases hg1 x with h | h <;> rw [h] <;> simp
  rw [Real.norm_eq_abs, abs_mul, h1, h2]; norm_num

theorem integral_add₃ {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

theorem integral_add₄ {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ =
      ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x => f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add₃ h₁ h₂ h₃]

theorem integral_add₆ {f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (h₆ : Integrable f₆ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x) ∂μ =
      ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ + ∫ x, f₅ x ∂μ +
        ∫ x, f₆ x ∂μ := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x => f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  have h1234 : Integrable (fun x => f₁ x + f₂ x + f₃ x + f₄ x) μ := h123.add h₄
  have h12345 : Integrable (fun x => f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) μ := h1234.add h₅
  rw [integral_add h12345 h₆, integral_add h1234 h₅, integral_add₄ h₁ h₂ h₃ h₄]

end Integrals

/-! ### The two sign functions on the unit sphere -/

/-- The colouring on the unit sphere, as a sign function. -/
def phi₁ (c : E3 → Bool) (y : E3) : ℝ := spin (c y)

/-- The colouring on the sphere of radius `√2`, as a sign function of the unit direction. -/
noncomputable def phi₂ (c : E3 → Bool) (y : E3) : ℝ := spin (c ((√2 : ℝ) • y))

theorem measurable_spin : Measurable spin := Measurable.of_discrete

theorem measurable_phi₁ {c : E3 → Bool} (hc : Measurable c) : Measurable (phi₁ c) :=
  measurable_spin.comp hc

theorem measurable_phi₂ {c : E3 → Bool} (hc : Measurable c) : Measurable (phi₂ c) :=
  measurable_spin.comp (hc.comp (measurable_const_smul (√2 : ℝ)))

theorem sqrt_two_mul_inv : (√2 : ℝ) * (1 / √2) = 1 := by
  have h : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

theorem inv_sqrt_two_mul_self : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem phi₂_frameVec_smul (c : E3 → Bool) (p : E3 × E3 × E3) (a : Coord) :
    phi₂ c (frameVec p ((1 / √2 : ℝ) • a)) = spin (c (frameVec p a)) := by
  unfold phi₂
  rw [frameVec_smul, smul_smul, sqrt_two_mul_inv, one_smul]

/-! ### Coordinates of the vertices of an inscribed square

The inscribed unit square at height `h` has vertices `(±1/2, ±1/2, h)`; `sqV0, …, sqV3` list
them in cyclic order. -/

/-- Vertex `(-1/2, -1/2, h)`. -/
noncomputable def sqV0 (h : ℝ) : Coord := ![-(1 / 2), -(1 / 2), h]
/-- Vertex `(1/2, -1/2, h)`. -/
noncomputable def sqV1 (h : ℝ) : Coord := ![1 / 2, -(1 / 2), h]
/-- Vertex `(1/2, 1/2, h)`. -/
noncomputable def sqV2 (h : ℝ) : Coord := ![1 / 2, 1 / 2, h]
/-- Vertex `(-1/2, 1/2, h)`. -/
noncomputable def sqV3 (h : ℝ) : Coord := ![-(1 / 2), 1 / 2, h]

section Vertices

variable (h : ℝ) (p : E3 × E3 × E3)

theorem dot_sqV00 : dot (sqV0 h) (sqV0 h) = 1 / 2 + h * h := by
  simp only [sqV0, dot_vec]; ring
theorem dot_sqV11 : dot (sqV1 h) (sqV1 h) = 1 / 2 + h * h := by
  simp only [sqV1, dot_vec]; ring
theorem dot_sqV22 : dot (sqV2 h) (sqV2 h) = 1 / 2 + h * h := by
  simp only [sqV2, dot_vec]; ring
theorem dot_sqV33 : dot (sqV3 h) (sqV3 h) = 1 / 2 + h * h := by
  simp only [sqV3, dot_vec]; ring
theorem dot_sqV01 : dot (sqV0 h) (sqV1 h) = h * h := by
  simp only [sqV0, sqV1, dot_vec]; ring
theorem dot_sqV12 : dot (sqV1 h) (sqV2 h) = h * h := by
  simp only [sqV1, sqV2, dot_vec]; ring
theorem dot_sqV23 : dot (sqV2 h) (sqV3 h) = h * h := by
  simp only [sqV2, sqV3, dot_vec]; ring
theorem dot_sqV30 : dot (sqV3 h) (sqV0 h) = h * h := by
  simp only [sqV3, sqV0, dot_vec]; ring
theorem dot_sqV03 : dot (sqV0 h) (sqV3 h) = h * h := by
  simp only [sqV0, sqV3, dot_vec]; ring
theorem dot_sqV02 : dot (sqV0 h) (sqV2 h) = h * h - 1 / 2 := by
  simp only [sqV0, sqV2, dot_vec]; ring
theorem dot_sqV13 : dot (sqV1 h) (sqV3 h) = h * h - 1 / 2 := by
  simp only [sqV1, sqV3, dot_vec]; ring

theorem frameVec_sqV0 :
    frameVec p (sqV0 h) = -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + h • p.2.2 := by
  simp only [frameVec, fromCoord, sqV0]; simp; module

theorem frameVec_sqV1 :
    frameVec p (sqV1 h) = -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + h • p.2.2 + p.1 := by
  simp only [frameVec, fromCoord, sqV1]; simp; module

theorem frameVec_sqV2 :
    frameVec p (sqV2 h) =
      -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + h • p.2.2 + p.1 + p.2.1 := by
  simp only [frameVec, fromCoord, sqV2]; simp; module

theorem frameVec_sqV3 :
    frameVec p (sqV3 h) = -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + h • p.2.2 + p.2.1 := by
  simp only [frameVec, fromCoord, sqV3]; simp; module

end Vertices

/-- The vertices `±u/2 ± v/2 + h w` of the inscribed square lie on the sphere of radius
`√(1/2 + h²)`: radius `1` for `h = 1/√2` and radius `√2` for `h = √(3/2)`. -/
theorem norm_sq_frameVec_sqV {p : E3 × E3 × E3} (hp : IsFrame p.1 p.2.1 p.2.2) (h : ℝ) :
    ‖frameVec p (sqV0 h)‖ ^ 2 = 1 / 2 + h * h ∧ ‖frameVec p (sqV1 h)‖ ^ 2 = 1 / 2 + h * h ∧
      ‖frameVec p (sqV2 h)‖ ^ 2 = 1 / 2 + h * h ∧ ‖frameVec p (sqV3 h)‖ ^ 2 = 1 / 2 + h * h :=
  ⟨by rw [norm_fromCoord_sq hp, dot_sqV00], by rw [norm_fromCoord_sq hp, dot_sqV11],
    by rw [norm_fromCoord_sq hp, dot_sqV22], by rw [norm_fromCoord_sq hp, dot_sqV33]⟩

/-- If a square is not monochromatic then its four spins are not all equal. -/
theorem spins_not_all_equal {c : E3 → Bool} {x u v : E3} (h : ¬Mono c x u v) :
    ¬(spin (c x) = spin (c (x + u)) ∧ spin (c (x + u)) = spin (c (x + u + v)) ∧
      spin (c (x + u + v)) = spin (c (x + v))) := by
  rintro ⟨h1, h2, h3⟩
  have e1 := spin_injective h1
  have e2 := spin_injective h2
  have e3 := spin_injective h3
  exact h ⟨e1.symm, by rw [← e3, ← e2, ← e1], by rw [← e2, ← e1]⟩

/-- **Theorem 3** (the two-sphere inequality), assuming the spherical harmonic expansion.

Let `c` be a Borel colouring and let `(u, v, w)` be a Haar-random orthonormal frame.  Suppose
that the unit squares inscribed in the spheres of radii `1` and `√2` about the origin, with
vertices `±u/2 ± v/2 + w/√2` and `±u/2 ± v/2 + √(3/2) w` respectively, are almost surely not
monochromatic.  Then with probability at least `1/5917` the three points `u`, `v`, `u + v`
(the vertices other than the centre of the unit square `(0, u, u + v, v)`) have the same
colour. -/
theorem theorem3_of_expansion (hexp : HarmonicExpansion) {ρ : Measure (E3 × E3 × E3)}
    (hρ : IsHaarFrame ρ) {c : E3 → Bool} (hc : Measurable c)
    (h₁ : ∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (1 / √2 : ℝ) • p.2.2) p.1 p.2.1)
    (h₂ : ∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (√(3 / 2) : ℝ) • p.2.2) p.1 p.2.1) :
    ENNReal.ofReal (1 / 5917) ≤ ρ {p | c p.1 = c p.2.1 ∧ c p.2.1 = c (p.1 + p.2.1)} := by
  have := hρ.isProbabilityMeasure
  have hrr := inv_sqrt_two_mul_self
  have hTT : (√(3 / 2) : ℝ) * √(3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have hs₁ : ∀ y, IsSign (phi₁ c y) := fun y => spin_cases _
  have hs₂ : ∀ y, IsSign (phi₂ c y) := fun y => spin_cases _
  obtain ⟨G, hG⟩ := hexp ρ hρ (phi₁ c) (phi₂ c) (measurable_phi₁ hc) (measurable_phi₂ hc) hs₁ hs₂
  have hI₁₁ : ∀ a b : Coord,
      Integrable (fun p => phi₁ c (frameVec p a) * phi₁ c (frameVec p b)) ρ := fun a b =>
    integrable_sign_mul ((measurable_phi₁ hc).comp (measurable_frameVec a))
      ((measurable_phi₁ hc).comp (measurable_frameVec b)) (fun _ => hs₁ _) (fun _ => hs₁ _)
  have hI₁₂ : ∀ a b : Coord,
      Integrable (fun p => phi₁ c (frameVec p a) * phi₂ c (frameVec p b)) ρ := fun a b =>
    integrable_sign_mul ((measurable_phi₁ hc).comp (measurable_frameVec a))
      ((measurable_phi₂ hc).comp (measurable_frameVec b)) (fun _ => hs₁ _) (fun _ => hs₂ _)
  have hI₂₂ : ∀ a b : Coord,
      Integrable (fun p => phi₂ c (frameVec p a) * phi₂ c (frameVec p b)) ρ := fun a b =>
    integrable_sign_mul ((measurable_phi₂ hc).comp (measurable_frameVec a))
      ((measurable_phi₂ hc).comp (measurable_frameVec b)) (fun _ => hs₂ _) (fun _ => hs₂ _)
  -- Step 2, first relation: the inner square gives `C₁₁(1/2) ≤ 0`.
  have side : G.C11 (1 / 2) ≤ 0 := by
    have u0 : dot (sqV0 (1 / √2)) (sqV0 (1 / √2)) = 1 := by rw [dot_sqV00, hrr]; norm_num
    have u1 : dot (sqV1 (1 / √2)) (sqV1 (1 / √2)) = 1 := by rw [dot_sqV11, hrr]; norm_num
    have u2 : dot (sqV2 (1 / √2)) (sqV2 (1 / √2)) = 1 := by rw [dot_sqV22, hrr]; norm_num
    have u3 : dot (sqV3 (1 / √2)) (sqV3 (1 / √2)) = 1 := by rw [dot_sqV33, hrr]; norm_num
    have e01 := (hG _ _ u0 u1).1
    have e12 := (hG _ _ u1 u2).1
    have e23 := (hG _ _ u2 u3).1
    have e30 := (hG _ _ u3 u0).1
    rw [dot_sqV01, hrr] at e01
    rw [dot_sqV12, hrr] at e12
    rw [dot_sqV23, hrr] at e23
    rw [dot_sqV30, hrr] at e30
    have hint := integral_add₄ (hI₁₁ (sqV0 (1 / √2)) (sqV1 (1 / √2)))
      (hI₁₁ (sqV1 (1 / √2)) (sqV2 (1 / √2))) (hI₁₁ (sqV2 (1 / √2)) (sqV3 (1 / √2)))
      (hI₁₁ (sqV3 (1 / √2)) (sqV0 (1 / √2)))
    rw [e01, e12, e23, e30] at hint
    have hle : ∫ p, (phi₁ c (frameVec p (sqV0 (1 / √2))) * phi₁ c (frameVec p (sqV1 (1 / √2))) +
        phi₁ c (frameVec p (sqV1 (1 / √2))) * phi₁ c (frameVec p (sqV2 (1 / √2))) +
        phi₁ c (frameVec p (sqV2 (1 / √2))) * phi₁ c (frameVec p (sqV3 (1 / √2))) +
        phi₁ c (frameVec p (sqV3 (1 / √2))) * phi₁ c (frameVec p (sqV0 (1 / √2)))) ∂ρ ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [h₁] with p hp
      simp only [Pi.zero_apply, frameVec_sqV0, frameVec_sqV1, frameVec_sqV2, frameVec_sqV3, phi₁]
      exact side_sum_nonpos (spin_cases _) (spin_cases _) (spin_cases _) (spin_cases _)
        (spins_not_all_equal hp)
    linarith
  -- Step 2, second relation: the outer square gives `2 C₂₂(3/4) + C₂₂(1/2) ≤ 0`.
  have six : 2 * G.C22 (3 / 4) + G.C22 (1 / 2) ≤ 0 := by
    have hu : ∀ w : Coord, dot w w = 1 / 2 + √(3 / 2) * √(3 / 2) →
        dot ((1 / √2 : ℝ) • w) ((1 / √2 : ℝ) • w) = 1 := by
      intro w hw; rw [dot_smul_smul, hw, hrr, hTT]; norm_num
    have u0 := hu _ (dot_sqV00 _)
    have u1 := hu _ (dot_sqV11 _)
    have u2 := hu _ (dot_sqV22 _)
    have u3 := hu _ (dot_sqV33 _)
    have e01 := (hG _ _ u0 u1).2.2
    have e02 := (hG _ _ u0 u2).2.2
    have e03 := (hG _ _ u0 u3).2.2
    have e12 := (hG _ _ u1 u2).2.2
    have e13 := (hG _ _ u1 u3).2.2
    have e23 := (hG _ _ u2 u3).2.2
    have adj : (1 / √2 : ℝ) * (1 / √2) * (√(3 / 2) * √(3 / 2)) = 3 / 4 := by
      rw [hrr, hTT]; norm_num
    have diag : (1 / √2 : ℝ) * (1 / √2) * (√(3 / 2) * √(3 / 2) - 1 / 2) = 1 / 2 := by
      rw [hrr, hTT]; norm_num
    rw [dot_smul_smul, dot_sqV01, adj] at e01
    rw [dot_smul_smul, dot_sqV02, diag] at e02
    rw [dot_smul_smul, dot_sqV03, adj] at e03
    rw [dot_smul_smul, dot_sqV12, adj] at e12
    rw [dot_smul_smul, dot_sqV13, diag] at e13
    rw [dot_smul_smul, dot_sqV23, adj] at e23
    have hint := integral_add₆ (hI₂₂ _ _) (hI₂₂ _ _) (hI₂₂ _ _) (hI₂₂ _ _) (hI₂₂ _ _) (hI₂₂ _ _)
      (f₁ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))))
      (f₂ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))))
      (f₃ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2))))
      (f₄ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))))
      (f₅ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2))))
      (f₆ := fun p => phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))) *
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2))))
    rw [e01, e02, e03, e12, e13, e23] at hint
    have hle : ∫ p, (phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))) +
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))) +
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV0 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2))) +
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))) +
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV1 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2))) +
        phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV2 √(3 / 2))) *
          phi₂ c (frameVec p ((1 / √2 : ℝ) • sqV3 √(3 / 2)))) ∂ρ ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [h₂] with p hp
      simp only [Pi.zero_apply, phi₂_frameVec_smul, frameVec_sqV0, frameVec_sqV1, frameVec_sqV2,
        frameVec_sqV3]
      exact six_sum_nonpos (spin_cases _) (spin_cases _) (spin_cases _) (spin_cases _)
        (spins_not_all_equal hp)
    linarith
  -- Equation (1): the three pair correlations of `u, v, u + v`.
  have ue1 : dot ![1, 0, 0] ![1, 0, 0] = 1 := by simp
  have ue2 : dot ![0, 1, 0] ![0, 1, 0] = 1 := by simp
  have ue3 : dot ((1 / √2 : ℝ) • ![1, 1, 0]) ((1 / √2 : ℝ) • ![1, 1, 0]) = 1 := by
    rw [dot_smul_smul, hrr]; simp; norm_num
  have f12 := (hG _ _ ue1 ue2).1
  have f13 := (hG _ _ ue1 ue3).2.1
  have f23 := (hG _ _ ue2 ue3).2.1
  have d12 : dot ![1, 0, 0] ![0, 1, 0] = 0 := by simp
  have d13 : dot ![1, 0, 0] ((1 / √2 : ℝ) • ![1, 1, 0]) = 1 / √2 := by simp [dot]
  have d23 : dot ![0, 1, 0] ((1 / √2 : ℝ) • ![1, 1, 0]) = 1 / √2 := by simp [dot]
  rw [d12] at f12
  rw [d13] at f13
  rw [d23] at f23
  have hint := integral_add₃ (hI₁₁ ![1, 0, 0] ![0, 1, 0])
    (hI₁₂ ![1, 0, 0] ((1 / √2 : ℝ) • ![1, 1, 0])) (hI₁₂ ![0, 1, 0] ((1 / √2 : ℝ) • ![1, 1, 0]))
  rw [f12, f13, f23] at hint
  -- the integrand is `4 · 1_S - 1`
  set S : Set (E3 × E3 × E3) := {p | c p.1 = c p.2.1 ∧ c p.2.1 = c (p.1 + p.2.1)} with hS
  have hSm : MeasurableSet S := by
    have m1 : Measurable fun p : E3 × E3 × E3 => c p.1 := hc.comp measurable_fst
    have m2 : Measurable fun p : E3 × E3 × E3 => c p.2.1 :=
      hc.comp (measurable_fst.comp measurable_snd)
    have m3 : Measurable fun p : E3 × E3 × E3 => c (p.1 + p.2.1) :=
      hc.comp (measurable_fst.add (measurable_fst.comp measurable_snd))
    exact (measurableSet_eq_fun m1 m2).inter (measurableSet_eq_fun m2 m3)
  have hpt : ∀ p : E3 × E3 × E3,
      phi₁ c (frameVec p ![1, 0, 0]) * phi₁ c (frameVec p ![0, 1, 0]) +
        phi₁ c (frameVec p ![1, 0, 0]) * phi₂ c (frameVec p ((1 / √2 : ℝ) • ![1, 1, 0])) +
        phi₁ c (frameVec p ![0, 1, 0]) * phi₂ c (frameVec p ((1 / √2 : ℝ) • ![1, 1, 0])) =
      4 * S.indicator (fun _ => (1 : ℝ)) p - 1 := by
    intro p
    have v1 : frameVec p ![1, 0, 0] = p.1 := by simp [frameVec, fromCoord]
    have v2 : frameVec p ![0, 1, 0] = p.2.1 := by simp [frameVec, fromCoord]
    have v3 : frameVec p ![1, 1, 0] = p.1 + p.2.1 := by simp [frameVec, fromCoord]
    rw [phi₂_frameVec_smul, v1, v2, v3]
    simp only [phi₁]
    rw [triple_sum_eq (spin_cases _) (spin_cases _) (spin_cases _)]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, ite_eq_left ⟨congrArg spin hp.1, congrArg spin hp.2⟩]; norm_num
    · rw [Set.indicator_of_notMem hp, ite_eq_right]
      · norm_num
      · rintro ⟨e1, e2⟩; exact hp ⟨spin_injective e1, spin_injective e2⟩
  have hSint : ∫ p, (4 * S.indicator (fun _ => (1 : ℝ)) p - 1) ∂ρ = 4 * ρ.real S - 1 := by
    have hi : Integrable (S.indicator fun _ => (1 : ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator hSm
    rw [integral_sub (hi.const_mul 4) (integrable_const 1), integral_const_mul,
      integral_indicator_const _ hSm]
    simp
  have hq : G.C11 0 + 2 * G.C12 (1 / √2) = 4 * ρ.real S - 1 := by
    rw [← hSint, ← integral_congr_ae (Filter.Eventually.of_forall hpt), hint]; ring
  have hbound := G.triple_bound side six
  rw [hq] at hbound
  have hfin : ρ S ≠ ⊤ := measure_ne_top ρ S
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  have : (ρ S).toReal = ρ.real S := rfl
  linarith

/-- **Theorem 3** as a proposition (for every Haar frame law and every Borel colouring). -/
def TwoSphereInequality : Prop :=
  ∀ ρ : Measure (E3 × E3 × E3), IsHaarFrame ρ → ∀ c : E3 → Bool, Measurable c →
    (∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (1 / √2 : ℝ) • p.2.2) p.1 p.2.1) →
    (∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (√(3 / 2) : ℝ) • p.2.2) p.1 p.2.1) →
    ENNReal.ofReal (1 / 5917) ≤ ρ {p | c p.1 = c p.2.1 ∧ c p.2.1 = c (p.1 + p.2.1)}

/-- The spherical harmonic expansion implies Theorem 3. -/
theorem twoSphereInequality_of_expansion (hexp : HarmonicExpansion) : TwoSphereInequality :=
  fun _ hρ _ hc h₁ h₂ => theorem3_of_expansion hexp hρ hc h₁ h₂

end UnitSquare
