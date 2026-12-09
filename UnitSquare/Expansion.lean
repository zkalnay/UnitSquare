module

public import UnitSquare.SphereL2
public import UnitSquare.LegendrePoly
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The spherical harmonic expansion of the two-point correlations

This file proves `HarmonicExpansion` (Lemma 2 and Step 3 of Theorem 3 of the paper):
for measurable sign functions `φ₁, φ₂` and a Haar-random frame `p`,

  `∫ φ_i(p a) φ_j(p b) dρ = ∑_l P_l(a · b) ⟨Π_l φ_i, Π_l φ_j⟩`,

where `Π_l` is the orthogonal projection of `L²` of the sphere onto the spherical harmonics of
degree `l`.

* `inner_pull_harm`: the Funk–Hecke formula `⟨g ∘ a, h ∘ b⟩ = P_m(a · b) ⟨g, h⟩` for an
  arbitrary `g ∈ L²` and a spherical harmonic `h` of degree `m`;
* `harmL2_inner_eq_zero`: spherical harmonics of different degrees are orthogonal (apply
  Funk–Hecke on both sides and use that `P_l ≠ P_m` somewhere on `[-1, 1]`);
* `hasSum_harmProj`: every `f ∈ L²` is the sum of its harmonic components;
* `harmonicExpansion`: the expansion.

The identification of the Hilbert-sum coefficients with orthogonal projections in
`hasSum_harmProj` follows the argument of `harmonicHilbertSum_coefficient` in the
`openai/math` repository (Apache-2.0).
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace Real ENNReal

namespace UnitSquare

variable {ρ : Measure (E3 × E3 × E3)}

/-! ### Pulling functions on the sphere back to frames -/

/-- Composition with `p ↦ p a`, an isometry from `L²` of the sphere into `L²` of the frames. -/
noncomputable def pull (hρ : IsHaarFrame ρ) {a : Coord} (ha : dot a a = 1) :
    Lp ℝ 2 (sphereLaw ρ) →ₗᵢ[ℝ] Lp ℝ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun p => frameVec p a) (hρ.measurePreserving_frameVec ha)

theorem inner_pull_toLp (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1)
    {g h : E3 → ℝ} (hg : MemLp g 2 (sphereLaw ρ)) (hh : MemLp h 2 (sphereLaw ρ)) :
    ⟪pull hρ ha (hg.toLp g), pull hρ hb (hh.toLp h)⟫_ℝ =
      ∫ p, g (frameVec p a) * h (frameVec p b) ∂ρ := by
  have e1 : pull hρ ha (hg.toLp g) =
      (hg.comp_measurePreserving (hρ.measurePreserving_frameVec ha)).toLp _ := rfl
  have e2 : pull hρ hb (hh.toLp h) =
      (hh.comp_measurePreserving (hρ.measurePreserving_frameVec hb)).toLp _ := rfl
  rw [e1, e2, inner_toLp]
  rfl

/-! ### The Funk–Hecke formula in `L²` -/

theorem inner_pull_polyL2 (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1)
    (hb : dot b b = 1) (P : Poly) {m : ℕ} {Q : Poly} (hQ : Q ∈ harmPoly m) :
    ⟪pull hρ ha (polyL2 hρ P), pull hρ hb (polyL2 hρ Q)⟫_ℝ =
      legendre (dot a b) m * ⟪polyL2 hρ P, polyL2 hρ Q⟫_ℝ := by
  obtain ⟨hQh, hQL⟩ := mem_harmPoly.mp hQ
  rw [polyL2_apply, polyL2_apply, inner_pull_toLp, inner_toLp,
    hρ.funkHecke_poly ha hb P hQh hQL]
  congr 1
  rw [integral_map measurable_fst.aemeasurable]
  exact ((continuous_pfun P).mul (continuous_pfun Q)).aestronglyMeasurable

/-- **The Funk–Hecke formula.**  For `g ∈ L²` of the sphere, a spherical harmonic `h` of
degree `m` and unit vectors `a, b`: `⟨g ∘ a, h ∘ b⟩ = P_m(a · b) ⟨g, h⟩`. -/
theorem inner_pull_harm (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1)
    {m : ℕ} {h : Lp ℝ 2 (sphereLaw ρ)} (hh : h ∈ harmL2 hρ m) (g : Lp ℝ 2 (sphereLaw ρ)) :
    ⟪pull hρ ha g, pull hρ hb h⟫_ℝ = legendre (dot a b) m * ⟪g, h⟫_ℝ := by
  have stepA : ∀ Q ∈ harmPoly m, ∀ g : Lp ℝ 2 (sphereLaw ρ),
      ⟪pull hρ ha g, pull hρ hb (polyL2 hρ Q)⟫_ℝ =
        legendre (dot a b) m * ⟪g, polyL2 hρ Q⟫_ℝ := by
    intro Q hQ g
    refine hρ.denseRange_polyL2.induction_on g ?_ (fun P => inner_pull_polyL2 hρ ha hb P hQ)
    exact isClosed_eq ((pull hρ ha).continuous.inner continuous_const)
      (continuous_const.mul (continuous_id.inner continuous_const))
  have hclosed : IsClosed {h : Lp ℝ 2 (sphereLaw ρ) |
      ⟪pull hρ ha g, pull hρ hb h⟫_ℝ = legendre (dot a b) m * ⟪g, h⟫_ℝ} :=
    isClosed_eq (continuous_const.inner (pull hρ hb).continuous)
      (continuous_const.mul (continuous_const.inner continuous_id))
  have hsub : (((harmPoly m).map (polyL2 hρ) : Submodule ℝ (Lp ℝ 2 (sphereLaw ρ))) :
      Set (Lp ℝ 2 (sphereLaw ρ))) ⊆ {h : Lp ℝ 2 (sphereLaw ρ) |
        ⟪pull hρ ha g, pull hρ hb h⟫_ℝ = legendre (dot a b) m * ⟪g, h⟫_ℝ} := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact stepA Q hQ g
  exact closure_minimal hsub hclosed hh

/-! ### Orthogonality and completeness -/

/-- Spherical harmonics of different degrees are orthogonal. -/
theorem harmL2_inner_eq_zero (hρ : IsHaarFrame ρ) {l m : ℕ} (hlm : l ≠ m)
    {g h : Lp ℝ 2 (sphereLaw ρ)} (hg : g ∈ harmL2 hρ l) (hh : h ∈ harmL2 hρ m) :
    ⟪g, h⟫_ℝ = 0 := by
  obtain ⟨z, hz, hne⟩ := exists_legendre_ne hlm
  have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have ha : dot ![1, 0, 0] ![1, 0, 0] = 1 := by simp
  have hb : dot ![z, √(1 - z ^ 2), 0] ![z, √(1 - z ^ 2), 0] = 1 := by
    rw [dot_vec]
    nlinarith [Real.sq_sqrt hz2]
  have hab : dot ![1, 0, 0] ![z, √(1 - z ^ 2), 0] = z := by simp
  have h1 := inner_pull_harm hρ ha hb hh g
  have h2 : ⟪pull hρ ha g, pull hρ hb h⟫_ℝ = legendre z l * ⟪g, h⟫_ℝ := by
    calc ⟪pull hρ ha g, pull hρ hb h⟫_ℝ = ⟪pull hρ hb h, pull hρ ha g⟫_ℝ := real_inner_comm _ _
      _ = legendre (dot ![z, √(1 - z ^ 2), 0] ![1, 0, 0]) l * ⟪h, g⟫_ℝ :=
          inner_pull_harm hρ hb ha hg h
      _ = legendre z l * ⟪g, h⟫_ℝ := by rw [dot_comm, hab, real_inner_comm]
  rw [hab] at h1
  have h3 : (legendre z l - legendre z m) * ⟪g, h⟫_ℝ = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0

noncomputable instance (hρ : IsHaarFrame ρ) (m : ℕ) : CompleteSpace (harmL2 hρ m) := by
  unfold harmL2
  infer_instance

theorem harmL2_orthogonalFamily (hρ : IsHaarFrame ρ) :
    OrthogonalFamily ℝ (fun m => harmL2 hρ m) (fun m => (harmL2 hρ m).subtypeₗᵢ) := by
  intro l m hlm g h
  exact harmL2_inner_eq_zero hρ hlm g.2 h.2

theorem harmL2_isHilbertSum (hρ : IsHaarFrame ρ) :
    IsHilbertSum ℝ (fun m => harmL2 hρ m) (fun m => (harmL2 hρ m).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal (fun m => harmL2 hρ m) (harmL2_orthogonalFamily hρ)
    (by rw [hρ.iSup_harmL2])

/-- Every element of `L²` of the sphere is the sum of its harmonic components. -/
theorem hasSum_harmProj (hρ : IsHaarFrame ρ) (f : Lp ℝ 2 (sphereLaw ρ)) :
    HasSum (fun m => (harmL2 hρ m).starProjection f) f := by
  have hV := harmL2_isHilbertSum hρ
  obtain ⟨w, hw⟩ : ∃ w, w = hV.linearIsometryEquiv f := ⟨_, rfl⟩
  have hs : HasSum (fun m => ((w m : harmL2 hρ m) : Lp ℝ 2 (sphereLaw ρ))) f := by
    have h := hV.hasSum_linearIsometryEquiv_symm w
    rw [hw, LinearIsometryEquiv.symm_apply_apply] at h
    rw [hw]
    exact h
  have hcoef : ∀ l, ((w l : harmL2 hρ l) : Lp ℝ 2 (sphereLaw ρ)) =
      (harmL2 hρ l).starProjection f := by
    intro l
    have hsp := ((harmL2 hρ l).starProjection).hasSum hs
    have hr : (fun m => (harmL2 hρ l).starProjection
        ((w m : harmL2 hρ m) : Lp ℝ 2 (sphereLaw ρ))) =
        fun m => if m = l then ((w l : harmL2 hρ l) : Lp ℝ 2 (sphereLaw ρ)) else 0 := by
      funext m
      split_ifs with hml
      · subst hml
        exact Submodule.starProjection_eq_self_iff.mpr (w m).2
      · rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        intro u hu
        exact harmL2_inner_eq_zero hρ (fun h => hml h.symm) hu (w m).2
    rw [hr] at hsp
    exact (hasSum_ite_eq l _).unique hsp
  simpa only [hcoef] using hs

theorem inner_starProjection_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] (f g : E) :
    ⟪K.starProjection f, K.starProjection g⟫_ℝ = ⟪f, K.starProjection g⟫_ℝ := by
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

/-- Parseval. -/
theorem hasSum_inner_harmProj (hρ : IsHaarFrame ρ) (f g : Lp ℝ 2 (sphereLaw ρ)) :
    HasSum (fun m => ⟪(harmL2 hρ m).starProjection f, (harmL2 hρ m).starProjection g⟫_ℝ)
      ⟪f, g⟫_ℝ := by
  have hL := (innerSL ℝ f).hasSum (hasSum_harmProj hρ g)
  simp only [innerSL_apply_apply] at hL
  simpa only [inner_starProjection_starProjection] using hL

/-- The expansion of `⟨f ∘ a, g ∘ b⟩` in Legendre polynomials of `a · b`. -/
theorem hasSum_inner_pull (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1)
    (hb : dot b b = 1) (f g : Lp ℝ 2 (sphereLaw ρ)) :
    HasSum (fun m => legendre (dot a b) m *
        ⟪(harmL2 hρ m).starProjection f, (harmL2 hρ m).starProjection g⟫_ℝ)
      ⟪pull hρ ha f, pull hρ hb g⟫_ℝ := by
  have hL := ((innerSL ℝ (pull hρ ha f)).comp (pull hρ hb).toContinuousLinearMap).hasSum
    (hasSum_harmProj hρ g)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap] at hL
  have e : ∀ m, ⟪pull hρ ha f, pull hρ hb ((harmL2 hρ m).starProjection g)⟫_ℝ =
      legendre (dot a b) m *
        ⟪(harmL2 hρ m).starProjection f, (harmL2 hρ m).starProjection g⟫_ℝ := by
    intro m
    rw [inner_pull_harm hρ ha hb (Submodule.starProjection_apply_mem _ _) f,
      inner_starProjection_starProjection]
  simpa only [e] using hL

/-! ### The expansion -/

/-- **Lemma 2 and Step 3 of Theorem 3.**  The two-point correlations of two sign functions
under a Haar-random frame have a Legendre expansion with positive semidefinite coefficient
matrices of traces summing to one. -/
theorem harmonicExpansion : HarmonicExpansion := by
  intro ρ hρ φ₁ φ₂ hφ₁ hφ₂ hs₁ hs₂
  have := hρ.isProbabilityMeasure
  have hb₁ : ∀ x : E3, ‖x‖ = 1 → ‖φ₁ x‖ ≤ 1 := fun x _ => by
    rcases hs₁ x with h | h <;> rw [h] <;> simp
  have hb₂ : ∀ x : E3, ‖x‖ = 1 → ‖φ₂ x‖ ≤ 1 := fun x _ => by
    rcases hs₂ x with h | h <;> rw [h] <;> simp
  have m₁ : MemLp φ₁ 2 (sphereLaw ρ) := hρ.memLp_of_bound hφ₁.aestronglyMeasurable hb₁
  have m₂ : MemLp φ₂ 2 (sphereLaw ρ) := hρ.memLp_of_bound hφ₂.aestronglyMeasurable hb₂
  have n₁ : ⟪m₁.toLp φ₁, m₁.toLp φ₁⟫_ℝ = 1 := by
    rw [inner_toLp]
    have h : ∀ x, φ₁ x * φ₁ x = 1 := fun x => by
      rcases hs₁ x with h | h <;> rw [h] <;> norm_num
    simp [h]
  have n₂ : ⟪m₂.toLp φ₂, m₂.toLp φ₂⟫_ℝ = 1 := by
    rw [inner_toLp]
    have h : ∀ x, φ₂ x * φ₂ x = 1 := fun x => by
      rcases hs₂ x with h | h <;> rw [h] <;> norm_num
    simp [h]
  refine ⟨{
    g11 := fun m => ⟪(harmL2 hρ m).starProjection (m₁.toLp φ₁),
      (harmL2 hρ m).starProjection (m₁.toLp φ₁)⟫_ℝ
    g12 := fun m => ⟪(harmL2 hρ m).starProjection (m₁.toLp φ₁),
      (harmL2 hρ m).starProjection (m₂.toLp φ₂)⟫_ℝ
    g22 := fun m => ⟪(harmL2 hρ m).starProjection (m₂.toLp φ₂),
      (harmL2 hρ m).starProjection (m₂.toLp φ₂)⟫_ℝ
    nonneg11 := fun m => real_inner_self_nonneg
    nonneg22 := fun m => real_inner_self_nonneg
    psd := fun m => by
      rw [sq]
      exact real_inner_mul_inner_self_le _ _
    hasSum11 := n₁ ▸ hasSum_inner_harmProj hρ (m₁.toLp φ₁) (m₁.toLp φ₁)
    hasSum22 := n₂ ▸ hasSum_inner_harmProj hρ (m₂.toLp φ₂) (m₂.toLp φ₂) }, ?_⟩
  intro a b ha hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_pull_toLp hρ ha hb m₁ m₁]
    exact (hasSum_inner_pull hρ ha hb (m₁.toLp φ₁) (m₁.toLp φ₁)).tsum_eq.symm
  · rw [← inner_pull_toLp hρ ha hb m₁ m₂]
    exact (hasSum_inner_pull hρ ha hb (m₁.toLp φ₁) (m₂.toLp φ₂)).tsum_eq.symm
  · rw [← inner_pull_toLp hρ ha hb m₂ m₂]
    exact (hasSum_inner_pull hρ ha hb (m₂.toLp φ₂) (m₂.toLp φ₂)).tsum_eq.symm

end UnitSquare
