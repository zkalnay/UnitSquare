module

public import UnitSquare.Archimedes
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Sums of two independent vectors of Haar frames are absolutely continuous

For a Haar frame law `ρ` and nonzero coordinate vectors `a, b`, the law of `p a + q b` for
independent Haar frames `p, q` is absolutely continuous with respect to Lebesgue measure
(`IsHaarFrame.sum_absolutelyContinuous`).  This is Step 4 of Lemma 4 of the paper (the measure
`K * K` has a density).

The proof does not compute the density.  By left invariance `p a + q b` has the law of
`p (a + q b)`, a uniformly rotated copy of the vector `a + q b`.  Its length is a smooth
function of the matrix entry `a · (q b)`, which is uniform on an interval by Archimedes'
theorem.  Finally a Lebesgue null set meets almost every sphere about the origin in a null set
(`IsHaarFrame.radMass_ae_zero`), by rotation invariance of Lebesgue measure and integration in
polar coordinates.

The last part of the file is the abstract form of Steps 3–5 of Lemma 4 (`null_of_small`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Real ENNReal

namespace UnitSquare

variable {ρ : Measure (E3 × E3 × E3)}

/-! ### Spheres about the origin and null sets -/

/-- The mass that the uniform probability measure on the sphere of radius `t` gives to `N`. -/
noncomputable def radMass (ρ : Measure (E3 × E3 × E3)) (N : Set E3) (t : ℝ) : ℝ≥0∞ :=
  ρ {p | t • p.1 ∈ N}

theorem measurable_radMass [SFinite ρ] {N : Set E3} (hN : MeasurableSet N) :
    Measurable (radMass ρ N) := by
  have hm : Measurable fun z : ℝ × (E3 × E3 × E3) => z.1 • z.2.1 := by fun_prop
  exact measurable_measure_prodMk_left (hm hN)

/-- The law of `p y` only depends on the length of `y`. -/
theorem IsHaarFrame.measure_frameVec_mem (hρ : IsHaarFrame ρ) {N : Set E3}
    (hN : MeasurableSet N) (y : Coord) :
    ρ {p | frameVec p y ∈ N} = radMass ρ N (√(dot y y)) := by
  by_cases hy : dot y y = 0
  · have hy0 : y = 0 := dot_self_eq_zero hy
    subst hy0
    simp [radMass, frameVec, hy]
  · have hpos : 0 < dot y y := lt_of_le_of_ne (dot_self_nonneg y) (Ne.symm hy)
    have ht0 : 0 < √(dot y y) := Real.sqrt_pos.mpr hpos
    have htt : √(dot y y) * √(dot y y) = dot y y := Real.mul_self_sqrt hpos.le
    have hunit : dot ((√(dot y y))⁻¹ • y) ((√(dot y y))⁻¹ • y) = 1 := by
      rw [dot_smul_smul, ← mul_inv, htt, inv_mul_cancel₀ hy]
    have hmp := hρ.measurePreserving_frameVec hunit
    have hM : MeasurableSet {x : E3 | √(dot y y) • x ∈ N} :=
      (measurable_const_smul (√(dot y y))) hN
    have e : {p : E3 × E3 × E3 | frameVec p y ∈ N} =
        (fun p => frameVec p ((√(dot y y))⁻¹ • y)) ⁻¹' {x : E3 | √(dot y y) • x ∈ N} := by
      ext p
      show frameVec p y ∈ N ↔ √(dot y y) • frameVec p ((√(dot y y))⁻¹ • y) ∈ N
      rw [← frameVec_smul, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    rw [e, hmp.measure_preimage hM.nullMeasurableSet, Measure.map_apply measurable_fst hM]
    rfl

/-- **A Lebesgue null set meets almost every sphere about the origin in a null set.** -/
theorem IsHaarFrame.radMass_ae_zero (hρ : IsHaarFrame ρ) {N : Set E3} (hN : MeasurableSet N)
    (h0 : volume N = 0) : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), radMass ρ N t = 0 := by
  have := hρ.isProbabilityMeasure
  have hcont : Continuous fun z : (E3 × E3 × E3) × E3 => frameVec z.1 (coords z.2) := by
    have h := continuous_coord
    unfold frameVec fromCoord coords
    fun_prop
  have hs : MeasurableSet {z : (E3 × E3 × E3) × E3 | frameVec z.1 (coords z.2) ∈ N} :=
    hcont.measurable hN
  have h1 : (ρ.prod volume) {z : (E3 × E3 × E3) × E3 | frameVec z.1 (coords z.2) ∈ N} = 0 := by
    rw [Measure.prod_apply hs]
    have hz : ∀ᵐ p ∂ρ, volume
        (Prod.mk p ⁻¹' {z : (E3 × E3 × E3) × E3 | frameVec z.1 (coords z.2) ∈ N}) = 0 := by
      filter_upwards [hρ.isFrame] with p hp
      have hmp := (frameIso p hp).measurePreserving
      have h2 := hmp.measure_preimage hN.nullMeasurableSet
      rw [h0] at h2
      exact h2
    rw [lintegral_congr_ae hz]
    simp
  rw [Measure.prod_apply_symm hs] at h1
  have h2 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)).mp h1
  have h3 : ∀ᵐ y ∂(volume : Measure E3), radMass ρ N ‖y‖ = 0 := by
    filter_upwards [h2] with y hy
    have e := hρ.measure_frameVec_mem hN (coords y)
    have hn : √(dot (coords y) (coords y)) = ‖y‖ := by
      rw [← inner_eq_dot_coords, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
    rw [hn] at e
    rw [← e]
    exact hy
  -- integrate in polar coordinates
  have hf0 : (fun y : E3 => (radMass ρ N ‖y‖).toReal) =ᵐ[volume] 0 := by
    filter_upwards [h3] with y hy
    simp [hy]
  have hint : Integrable (fun y : E3 => (radMass ρ N ‖y‖).toReal) volume :=
    (integrable_congr hf0).mpr (integrable_zero _ _ _)
  have hI : ∫ y : E3, (radMass ρ N ‖y‖).toReal = 0 := by
    rw [integral_congr_ae hf0]
    simp
  have hion := (integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun t => (radMass ρ N t).toReal)).mp hint
  have hrad := integral_fun_norm_addHaar (volume : Measure E3) (fun t => (radMass ρ N t).toReal)
  rw [hI] at hrad
  rw [finrank_euclideanSpace_fin] at hrad hion
  simp only [show (3 - 1 : ℕ) = 2 from rfl] at hrad hion
  have hball : (volume : Measure E3).real (Metric.ball 0 1) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne).ne'
  have hzero : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 • (radMass ρ N t).toReal = 0 := by
    have h4 := hrad.symm
    rw [nsmul_eq_mul, smul_eq_mul] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · norm_num at h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 hball
      · exact h6
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => t ^ 2 • (radMass ρ N t).toReal :=
    Filter.Eventually.of_forall fun t => smul_nonneg (by positivity) ENNReal.toReal_nonneg
  have h5 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hion).mp hzero
  filter_upwards [h5, ae_restrict_mem measurableSet_Ioi] with t ht htpos
  have ht' : t ^ 2 • (radMass ρ N t).toReal = 0 := ht
  rcases smul_eq_zero.mp ht' with h6 | h6
  · exact absurd h6 (pow_ne_zero _ (ne_of_gt htpos))
  · rcases (ENNReal.toReal_eq_zero_iff _).mp h6 with h7 | h7
    · exact h7
    · exact absurd h7 (measure_ne_top ρ _)

/-! ### The law of `p a + q b` -/

theorem continuous_frameVec (a : Coord) : Continuous fun p : E3 × E3 × E3 => frameVec p a := by
  unfold frameVec fromCoord
  fun_prop

theorem frameVec_tmul (p q : E3 × E3 × E3) (b : Coord) :
    frameVec (tmul p q) b = frameVec p (coords (frameVec q b)) := by
  rw [tmul, frameVec_act]
  congr 1

theorem coords_smul (k : ℝ) (x : E3) : coords (k • x) = k • coords x := by
  funext i
  simp

/-- The law of `p a + q b` in terms of the masses of spheres about the origin. -/
theorem IsHaarFrame.sum_preimage_measure (hρ : IsHaarFrame ρ) (a b : Coord) {N : Set E3}
    (hN : MeasurableSet N) :
    (ρ.prod ρ) ((fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
        frameVec z.1 a + frameVec z.2 b) ⁻¹' N) =
      ∫⁻ q, radMass ρ N (√(dot (a + coords (frameVec q b)) (a + coords (frameVec q b)))) ∂ρ := by
  have := hρ.isProbabilityMeasure
  have hsum : Measurable fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
      frameVec z.1 a + frameVec z.2 b :=
    ((measurable_frameVec a).comp measurable_fst).add ((measurable_frameVec b).comp measurable_snd)
  -- replace `q` by `p q`
  have hgm : Measurable (Function.uncurry fun p q : E3 × E3 × E3 => tmul p q) :=
    continuous_tmul.measurable
  have hg : ∀ᵐ p ∂ρ, Measure.map (tmul p) ρ = ρ := by
    filter_upwards [hρ.isFrame] with p hp using hρ.map_tmul_left hp
  have hΦ : MeasurePreserving (fun z : (E3 × E3 × E3) × (E3 × E3 × E3) => (z.1, tmul z.1 z.2))
      (ρ.prod ρ) (ρ.prod ρ) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ρ) hgm hg
  have hc1 : Continuous fun z : (E3 × E3 × E3) × (E3 × E3 × E3) => frameVec z.1 a :=
    Continuous.comp (g := fun p : E3 × E3 × E3 => frameVec p a) (f := Prod.fst)
      (continuous_frameVec a) continuous_fst
  have hc2 : Continuous fun z : (E3 × E3 × E3) × (E3 × E3 × E3) => frameVec (tmul z.1 z.2) b :=
    Continuous.comp (g := fun p : E3 × E3 × E3 => frameVec p b)
      (f := fun z : (E3 × E3 × E3) × (E3 × E3 × E3) => tmul z.1 z.2)
      (continuous_frameVec b) continuous_tmul
  have hcont : Continuous fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
      frameVec z.1 a + frameVec (tmul z.1 z.2) b := hc1.add hc2
  have hs' : MeasurableSet {z : (E3 × E3 × E3) × (E3 × E3 × E3) |
      frameVec z.1 a + frameVec (tmul z.1 z.2) b ∈ N} := hcont.measurable hN
  have h1 : (ρ.prod ρ) ((fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
        frameVec z.1 a + frameVec z.2 b) ⁻¹' N) =
      (ρ.prod ρ) {z : (E3 × E3 × E3) × (E3 × E3 × E3) |
        frameVec z.1 a + frameVec (tmul z.1 z.2) b ∈ N} :=
    (hΦ.measure_preimage (hsum hN).nullMeasurableSet).symm
  rw [h1, Measure.prod_apply_symm hs']
  refine lintegral_congr fun q => ?_
  have e : (fun p : E3 × E3 × E3 => (p, q)) ⁻¹' {z : (E3 × E3 × E3) × (E3 × E3 × E3) |
      frameVec z.1 a + frameVec (tmul z.1 z.2) b ∈ N} =
      {p : E3 × E3 × E3 | frameVec p (a + coords (frameVec q b)) ∈ N} := by
    ext p
    show frameVec p a + frameVec (tmul p q) b ∈ N ↔ frameVec p (a + coords (frameVec q b)) ∈ N
    rw [frameVec_tmul, frameVec_add]
  rw [e, hρ.measure_frameVec_mem hN]

/-- The squared length of `a + q b` for a frame `q`. -/
theorem sq_len_add_frameVec {q : E3 × E3 × E3} (hq : IsFrame q.1 q.2.1 q.2.2) (a b : Coord)
    {sa sb : ℝ} (hsa : sa ≠ 0) (hsb : sb ≠ 0) :
    dot (a + coords (frameVec q b)) (a + coords (frameVec q b)) =
      dot a a + dot b b + 2 * (sa * sb) * dot (sa⁻¹ • a) (coords (frameVec q (sb⁻¹ • b))) := by
  have h1 : dot (coords (frameVec q b)) (coords (frameVec q b)) = dot b b := by
    rw [← inner_eq_dot_coords, frameVec, inner_fromCoord hq]
  have h2 : dot (sa⁻¹ • a) (coords (frameVec q (sb⁻¹ • b))) =
      sa⁻¹ * sb⁻¹ * dot a (coords (frameVec q b)) := by
    rw [frameVec_smul, coords_smul, dot_smul_left, dot_smul_right]
    ring
  rw [dot_add_left, dot_add_right, dot_add_right, h1, h2, dot_comm (coords (frameVec q b)) a]
  field_simp
  ring

/-- If `g` vanishes almost everywhere on the positive half-line, then `s ↦ g (√(α + 2 m s))`
vanishes almost everywhere on `[-1, 1]` (for `0 < m`, `2 m ≤ α`). -/
theorem ae_sqrt_affine_eq_zero {g : ℝ → ℝ≥0∞} (hg : volume {t : ℝ | 0 < t ∧ g t ≠ 0} = 0)
    {α m : ℝ} (hm : 0 < m) (hα : 2 * m ≤ α) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), g (√(α + 2 * m * s)) = 0 := by
  have himg : volume ((fun t : ℝ => (t ^ 2 - α) / (2 * m)) '' {t : ℝ | 0 < t ∧ g t ≠ 0}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (by intro t _; fun_prop) hg
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null ?_ (measure_union_null himg (measure_singleton (-α / (2 * m))))
  intro s hs
  have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := by
    by_contra hcon
    exact hs fun h => absurd h hcon
  have hne : g (√(α + 2 * m * s)) ≠ 0 := fun h => hs fun _ => h
  have hnonneg : 0 ≤ α + 2 * m * s := by nlinarith [hsI.1]
  rcases (Real.sqrt_nonneg (α + 2 * m * s)).eq_or_lt with h | h
  · right
    have h0' : α + 2 * m * s = 0 := le_antisymm (Real.sqrt_eq_zero'.mp h.symm) hnonneg
    show s = -α / (2 * m)
    field_simp
    linarith
  · left
    refine ⟨√(α + 2 * m * s), ⟨h, hne⟩, ?_⟩
    show (√(α + 2 * m * s) ^ 2 - α) / (2 * m) = s
    rw [Real.sq_sqrt hnonneg]
    field_simp
    ring

/-- **Step 4 of Lemma 4.**  For independent Haar frames `p, q` and nonzero coordinate vectors
`a, b`, the law of `p a + q b` is absolutely continuous. -/
theorem IsHaarFrame.sum_absolutelyContinuous (hρ : IsHaarFrame ρ) {a b : Coord}
    (ha : 0 < dot a a) (hb : 0 < dot b b) :
    (ρ.prod ρ).map (fun z => frameVec z.1 a + frameVec z.2 b) ≪ (volume : Measure E3) := by
  have := hρ.isProbabilityMeasure
  have hsum : Measurable fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
      frameVec z.1 a + frameVec z.2 b :=
    ((measurable_frameVec a).comp measurable_fst).add ((measurable_frameVec b).comp measurable_snd)
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply hsum hN, hρ.sum_preimage_measure a b hN]
  -- notation
  obtain ⟨sa, hsa⟩ : ∃ sa : ℝ, sa = √(dot a a) := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, sb = √(dot b b) := ⟨_, rfl⟩
  have hsa0 : 0 < sa := hsa ▸ Real.sqrt_pos.mpr ha
  have hsb0 : 0 < sb := hsb ▸ Real.sqrt_pos.mpr hb
  have hsa2 : sa * sa = dot a a := hsa ▸ Real.mul_self_sqrt ha.le
  have hsb2 : sb * sb = dot b b := hsb ▸ Real.mul_self_sqrt hb.le
  have hua : dot (sa⁻¹ • a) (sa⁻¹ • a) = 1 := by
    rw [dot_smul_smul, ← mul_inv, hsa2, inv_mul_cancel₀ ha.ne']
  have hub : dot (sb⁻¹ • b) (sb⁻¹ • b) = 1 := by
    rw [dot_smul_smul, ← mul_inv, hsb2, inv_mul_cancel₀ hb.ne']
  have hm : 0 < sa * sb := mul_pos hsa0 hsb0
  have hα : 2 * (sa * sb) ≤ dot a a + dot b b := by nlinarith [sq_nonneg (sa - sb)]
  -- the squared length is an affine function of a uniform variable
  have hG : Measurable fun s : ℝ => radMass ρ N (√(dot a a + dot b b + 2 * (sa * sb) * s)) :=
    (measurable_radMass hN).comp (by fun_prop)
  have hξ : Measurable fun q : E3 × E3 × E3 =>
      dot (sa⁻¹ • a) (coords (frameVec q (sb⁻¹ • b))) := by
    have h := continuous_coord
    have hc : Continuous fun q : E3 × E3 × E3 =>
        dot (sa⁻¹ • a) (coords (frameVec q (sb⁻¹ • b))) := by
      unfold dot coords frameVec fromCoord
      fun_prop
    exact hc.measurable
  have hint : ∫⁻ q, radMass ρ N
        (√(dot (a + coords (frameVec q b)) (a + coords (frameVec q b)))) ∂ρ =
      ∫⁻ q, radMass ρ N (√(dot a a + dot b b +
        2 * (sa * sb) * dot (sa⁻¹ • a) (coords (frameVec q (sb⁻¹ • b))))) ∂ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hρ.isFrame] with q hq
    rw [sq_len_add_frameVec hq a b hsa0.ne' hsb0.ne']
  rw [hint, ← lintegral_map hG hξ, hρ.map_dot_frameVec_eq hua hub, lintegral_smul_measure]
  -- the integrand vanishes almost everywhere
  have hT : volume {t : ℝ | 0 < t ∧ radMass ρ N t ≠ 0} = 0 := by
    have h := hρ.radMass_ae_zero hN h0
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at h
    refine measure_mono_null ?_ h
    intro t ht
    exact fun hcon => ht.2 (hcon ht.1)
  rw [lintegral_congr_ae (ae_sqrt_affine_eq_zero hT hm hα)]
  simp

/-! ### The corners of a random unit square -/

/-- The sum of the laws of the three corners `p₁`, `p₂`, `p₁ + p₂` of the unit square
`(0; p₁, p₂)` other than the base point: a measure of total mass three.  In the paper this is
`K = 2 σ₁ + σ_{√2}`. -/
noncomputable def cornerMeasure (ρ : Measure (E3 × E3 × E3)) : Measure E3 :=
  ρ.map (fun p => frameVec p ![1, 0, 0]) + ρ.map (fun p => frameVec p ![0, 1, 0]) +
    ρ.map (fun p => frameVec p ![1, 1, 0])

theorem frameVec_e0 (p : E3 × E3 × E3) : frameVec p ![1, 0, 0] = p.1 := by
  rw [frameVec_vec]; simp

theorem frameVec_e1 (p : E3 × E3 × E3) : frameVec p ![0, 1, 0] = p.2.1 := by
  rw [frameVec_vec]; simp

theorem frameVec_e01 (p : E3 × E3 × E3) : frameVec p ![1, 1, 0] = p.1 + p.2.1 := by
  rw [frameVec_vec]; simp

theorem cornerMeasure_apply (ρ : Measure (E3 × E3 × E3)) {s : Set E3} (hs : MeasurableSet s) :
    cornerMeasure ρ s = ρ {p | p.1 ∈ s} + ρ {p | p.2.1 ∈ s} + ρ {p | p.1 + p.2.1 ∈ s} := by
  rw [cornerMeasure, add_apply, add_apply,
    Measure.map_apply (measurable_frameVec _) hs, Measure.map_apply (measurable_frameVec _) hs,
    Measure.map_apply (measurable_frameVec _) hs]
  simp only [Set.preimage, frameVec_e0, frameVec_e1, frameVec_e01]

instance [IsProbabilityMeasure ρ] : IsFiniteMeasure (cornerMeasure ρ) := by
  unfold cornerMeasure
  infer_instance

theorem IsHaarFrame.prod_map_null (hρ : IsHaarFrame ρ) {a b : Coord} (ha : 0 < dot a a)
    (hb : 0 < dot b b) {N : Set E3} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ((ρ.map fun p => frameVec p a).prod (ρ.map fun p => frameVec p b))
      ((fun z : E3 × E3 => z.1 + z.2) ⁻¹' N) = 0 := by
  have := hρ.isProbabilityMeasure
  have hadd : Measurable fun z : E3 × E3 => z.1 + z.2 := measurable_fst.add measurable_snd
  have h := hρ.sum_absolutelyContinuous ha hb h0
  have hsum : Measurable fun z : (E3 × E3 × E3) × (E3 × E3 × E3) =>
      frameVec z.1 a + frameVec z.2 b :=
    ((measurable_frameVec a).comp measurable_fst).add ((measurable_frameVec b).comp measurable_snd)
  rw [Measure.map_apply hsum hN] at h
  rw [Measure.map_prod_map _ _ (measurable_frameVec a) (measurable_frameVec b),
    Measure.map_apply ((measurable_frameVec a).prodMap (measurable_frameVec b)) (hadd hN)]
  exact h

/-- **Step 4 of Lemma 4.**  `K * K` is absolutely continuous. -/
theorem IsHaarFrame.cornerMeasure_conv_absolutelyContinuous (hρ : IsHaarFrame ρ) :
    ((cornerMeasure ρ).prod (cornerMeasure ρ)).map (fun z : E3 × E3 => z.1 + z.2) ≪
      (volume : Measure E3) := by
  have := hρ.isProbabilityMeasure
  have hadd : Measurable fun z : E3 × E3 => z.1 + z.2 := measurable_fst.add measurable_snd
  have h0 : (0 : ℝ) < dot ![1, 0, 0] ![1, 0, 0] := by simp
  have h1 : (0 : ℝ) < dot ![0, 1, 0] ![0, 1, 0] := by simp
  have h2 : (0 : ℝ) < dot ![1, 1, 0] ![1, 1, 0] := by simp
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hadd hN, cornerMeasure]
  simp only [Measure.add_prod, Measure.prod_add, add_apply,
    hρ.prod_map_null h0 h0 hN hN0, hρ.prod_map_null h0 h1 hN hN0, hρ.prod_map_null h0 h2 hN hN0,
    hρ.prod_map_null h1 h0 hN hN0, hρ.prod_map_null h1 h1 hN hN0, hρ.prod_map_null h1 h2 hN hN0,
    hρ.prod_map_null h2 h0 hN hN0, hρ.prod_map_null h2 h1 hN hN0, hρ.prod_map_null h2 h2 hN hN0,
    add_zero]

theorem IsHaarFrame.cornerMeasure_compl_closedBall (hρ : IsHaarFrame ρ) :
    cornerMeasure ρ (Metric.closedBall (0 : E3) 2)ᶜ = 0 := by
  rw [cornerMeasure_apply ρ measurableSet_closedBall.compl]
  have hz : ∀ᵐ p ∂ρ, p.1 ∈ Metric.closedBall (0 : E3) 2 ∧ p.2.1 ∈ Metric.closedBall (0 : E3) 2 ∧
      p.1 + p.2.1 ∈ Metric.closedBall (0 : E3) 2 := by
    filter_upwards [hρ.isFrame] with p hp
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hp.normA]; norm_num
    · rw [mem_closedBall_zero_iff, hp.normB]; norm_num
    · rw [mem_closedBall_zero_iff]
      calc ‖p.1 + p.2.1‖ ≤ ‖p.1‖ + ‖p.2.1‖ := norm_add_le _ _
        _ = 2 := by rw [hp.normA, hp.normB]; norm_num
  have n1 : ρ {p | p.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_eq_zero_iff_ae_notMem.mpr
      (show ∀ᵐ p ∂ρ, p ∉ {p : E3 × E3 × E3 | p.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} by
        filter_upwards [hz] with p hp using fun h => h hp.1)]
  have n2 : ρ {p | p.2.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_eq_zero_iff_ae_notMem.mpr
      (show ∀ᵐ p ∂ρ, p ∉ {p : E3 × E3 × E3 | p.2.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} by
        filter_upwards [hz] with p hp using fun h => h hp.2.1)]
  have n3 : ρ {p | p.1 + p.2.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_eq_zero_iff_ae_notMem.mpr
      (show ∀ᵐ p ∂ρ, p ∉ {p : E3 × E3 × E3 | p.1 + p.2.1 ∈ (Metric.closedBall (0 : E3) 2)ᶜ} by
        filter_upwards [hz] with p hp using fun h => h hp.2.2)]
  rw [n1, n2, n3]
  simp

/-! ### Steps 3–5 of Lemma 4 in abstract form -/

/-- An absolutely continuous finite measure is uniformly small on sets of small Lebesgue
measure. -/
theorem exists_small_measure {ν : Measure E3} [IsFiniteMeasure ν] (hac : ν ≪ volume)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ s : Set E3, MeasurableSet s → volume s < η → ν s < ε := by
  have h1 : ∫⁻ x, ν.rnDeriv volume x ∂volume ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top ν volume).ne
  obtain ⟨η, hη, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt h1 hε
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  have h2 := h s hsη
  rwa [Measure.setLIntegral_rnDeriv hac] at h2

/-- **Steps 3–5 of Lemma 4.**  Let `κ` be a finite measure on `ℝ³` carried by the ball of
radius `2` such that `κ * κ` is absolutely continuous.  There is `η > 0` such that, if a
measurable set `S` satisfies `κ (S - x) ≥ δ` for almost every `x ∈ S` and `S` has measure less
than `η` in the ball of radius `R + 4`, then `S` is null in the ball of radius `R`. -/
theorem null_of_small {κ : Measure E3} [IsFiniteMeasure κ] {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hac : (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) ≪ (volume : Measure E3))
    (hsupp : κ (Metric.closedBall (0 : E3) 2)ᶜ = 0) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set E3, MeasurableSet S →
      (∀ᵐ x ∂(volume : Measure E3), x ∈ S → δ ≤ κ ((fun y => x + y) ⁻¹' S)) →
      ∀ R : ℝ, volume (S ∩ Metric.ball 0 (R + 4)) < η → volume (S ∩ Metric.ball 0 R) = 0 := by
  have hadd : Measurable fun z : E3 × E3 => z.1 + z.2 := measurable_fst.add measurable_snd
  obtain ⟨η, hη, hηs⟩ := exists_small_measure hac (ε := δ * δ) (mul_ne_zero hδ hδ)
  refine ⟨η, hη, fun S hS hone R hR => ?_⟩
  have hA : MeasurableSet {z : E3 × E3 | z.1 + z.2 ∈ S} := hadd hS
  have hφ : Measurable fun x : E3 => κ ((fun y => x + y) ⁻¹' S) :=
    measurable_measure_prodMk_left hA
  -- the exceptional set
  have hZm : MeasurableSet {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ} :=
    hS.inter (hφ measurableSet_Iio)
  have hZ0 : volume {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hone] with x hx hxZ using absurd (hx hxZ.1) (not_le.mpr hxZ.2)
  have hZ1 : ∀ᵐ x ∂(volume : Measure E3),
      κ ((fun y => x + y) ⁻¹' {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}) = 0 := by
    have hB : MeasurableSet {z : E3 × E3 |
        z.1 + z.2 ∈ {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}} := hadd hZm
    have h1 : (volume.prod κ) {z : E3 × E3 |
        z.1 + z.2 ∈ {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}} = 0 := by
      rw [Measure.prod_apply_symm hB]
      have hy : ∀ y : E3, volume ((fun x : E3 => (x, y)) ⁻¹' {z : E3 × E3 |
          z.1 + z.2 ∈ {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}}) = 0 := by
        intro y
        have e : (fun x : E3 => (x, y)) ⁻¹' {z : E3 × E3 |
            z.1 + z.2 ∈ {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}} =
            (fun x : E3 => x + y) ⁻¹' {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ} := rfl
        rw [e, measure_preimage_add_right, hZ0]
      rw [lintegral_congr hy]
      simp
    exact Measure.measure_ae_null_of_prod_null h1
  -- `κ * κ` is carried by the ball of radius `4`
  have hsupp2 : (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) (Metric.closedBall (0 : E3) 4)ᶜ = 0 := by
    rw [Measure.map_apply hadd measurableSet_closedBall.compl]
    have h1 : (κ.prod κ) ((Metric.closedBall (0 : E3) 2)ᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hsupp, zero_mul]
    have h2 : (κ.prod κ) (Set.univ ×ˢ (Metric.closedBall (0 : E3) 2)ᶜ) = 0 := by
      rw [Measure.prod_prod, hsupp, mul_zero]
    refine measure_mono_null ?_ (measure_union_null h1 h2)
    intro z hz
    by_contra hcon
    have hz1 : z.1 ∈ Metric.closedBall (0 : E3) 2 := by
      by_contra h
      exact hcon (Or.inl ⟨h, Set.mem_univ _⟩)
    have hz2 : z.2 ∈ Metric.closedBall (0 : E3) 2 := by
      by_contra h
      exact hcon (Or.inr ⟨Set.mem_univ _, h⟩)
    apply hz
    rw [mem_closedBall_zero_iff] at hz1 hz2 ⊢
    calc ‖z.1 + z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ 4 := by linarith
  -- the main estimate
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hone, hZ1] with x hx hxZ hxS
  have hx1 : δ ≤ κ ((fun y => x + y) ⁻¹' S) := hx hxS.1
  have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hxS.2
  have hpre : MeasurableSet ((fun y : E3 => x + y) ⁻¹' S) := (measurable_const_add x) hS
  have hsec : MeasurableSet {z : E3 × E3 | x + (z.1 + z.2) ∈ S} :=
    ((measurable_const_add x).comp hadd) hS
  have htwo : δ * δ ≤ (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) ((fun y => x + y) ⁻¹' S) := by
    calc δ * δ ≤ δ * κ ((fun y => x + y) ⁻¹' S) := by gcongr
      _ = δ * κ ((fun y => x + y) ⁻¹' S \
            (fun y => x + y) ⁻¹' {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}) := by
          rw [measure_sdiff_null hxZ]
      _ = ∫⁻ _y in (fun y => x + y) ⁻¹' S \
            (fun y => x + y) ⁻¹' {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ}, δ ∂κ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in (fun y => x + y) ⁻¹' S \
            (fun y => x + y) ⁻¹' {x : E3 | x ∈ S ∧ κ ((fun y => x + y) ⁻¹' S) < δ},
            κ ((fun y' => x + y + y') ⁻¹' S) ∂κ := by
          refine setLIntegral_mono' (hpre.diff ((measurable_const_add x) hZm)) fun y hy => ?_
          exact not_lt.mp fun hlt => hy.2 ⟨hy.1, hlt⟩
      _ ≤ ∫⁻ y, κ ((fun y' => x + y + y') ⁻¹' S) ∂κ := setLIntegral_le_lintegral _ _
      _ = (κ.prod κ) {z : E3 × E3 | x + (z.1 + z.2) ∈ S} := by
          rw [Measure.prod_apply hsec]
          refine lintegral_congr fun y => ?_
          congr 1
          ext y'
          show x + y + y' ∈ S ↔ x + (y + y') ∈ S
          rw [add_assoc]
      _ = (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) ((fun y => x + y) ⁻¹' S) := by
          rw [Measure.map_apply hadd hpre]
          rfl
  have hloc : (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) ((fun y => x + y) ⁻¹' S) < δ * δ := by
    have hsub : (fun y : E3 => x + y) ⁻¹' S ⊆
        (fun y : E3 => x + y) ⁻¹' (S ∩ Metric.ball 0 (R + 4)) ∪ (Metric.closedBall (0 : E3) 4)ᶜ := by
      intro y hy
      by_cases hy4 : y ∈ Metric.closedBall (0 : E3) 4
      · left
        refine ⟨hy, ?_⟩
        rw [mem_closedBall_zero_iff] at hy4
        rw [mem_ball_zero_iff]
        calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
          _ < R + 4 := by linarith
      · right
        exact hy4
    have hm : MeasurableSet ((fun y : E3 => x + y) ⁻¹' (S ∩ Metric.ball 0 (R + 4))) :=
      (measurable_const_add x) (hS.inter measurableSet_ball)
    have hv : volume ((fun y : E3 => x + y) ⁻¹' (S ∩ Metric.ball 0 (R + 4))) < η := by
      rw [measure_preimage_add]
      exact hR
    calc (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) ((fun y => x + y) ⁻¹' S)
        ≤ (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2)
            ((fun y : E3 => x + y) ⁻¹' (S ∩ Metric.ball 0 (R + 4))) +
          (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2) (Metric.closedBall (0 : E3) 4)ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = (κ.prod κ).map (fun z : E3 × E3 => z.1 + z.2)
            ((fun y : E3 => x + y) ⁻¹' (S ∩ Metric.ball 0 (R + 4))) := by
          rw [hsupp2, add_zero]
      _ < δ * δ := hηs _ hm hv
  exact absurd htwo (not_le.mpr hloc)

end UnitSquare
