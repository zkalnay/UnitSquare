module

public import UnitSquare.FunkHecke
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Archimedes' theorem for the Haar frame law

A coordinate of a uniformly distributed point of the unit sphere is uniformly distributed on
`[-1, 1]` (`IsHaarFrame.map_coord`).  More generally, for unit coordinate vectors `a, b` the
matrix entry `a · (p b)` of a Haar-random frame `p` is uniform on `[-1, 1]`
(`IsHaarFrame.map_dot_frameVec`).

The proof computes moments.  Rotating the frame about its third vector and differentiating
gives `E[x^{n+2}] = (n + 1) E[x^n y^2]` for the first coordinates `x, y` of the first two
vectors; with `x² + y² + z² = 1` this is the recursion `(n + 3) m_{n+2} = (n + 1) m_n` of the
moments of the uniform law.  Weierstrass' theorem finishes the proof.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Real ENNReal

namespace UnitSquare

variable {ρ : Measure (E3 × E3 × E3)}

/-! ### Some coordinate frames -/

theorem rotCoordFrame01 (θ : ℝ) :
    IsCoordFrame ![Real.cos θ, Real.sin θ, 0] ![-Real.sin θ, Real.cos θ, 0] ![0, 0, 1] := by
  have h := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, by simp, ?_, by simp, by simp⟩
  · rw [dot_vec]; nlinarith
  · rw [dot_vec]; nlinarith
  · rw [dot_vec]; ring

theorem swapCoordFrame : IsCoordFrame ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] := by
  constructor <;> simp

theorem flipCoordFrame : IsCoordFrame ![-1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
  constructor <;> simp

theorem frameVec_vec_apply (p : E3 × E3 × E3) (x y z : ℝ) (i : Fin 3) :
    frameVec p ![x, y, z] i = x * p.1 i + y * p.2.1 i + z * p.2.2 i := by
  rw [frameVec_vec]
  simp

theorem continuous_fst_coord (i : Fin 3) : Continuous fun p : E3 × E3 × E3 => p.1 i :=
  (continuous_coord i).comp continuous_fst

theorem continuous_snd_coord (i : Fin 3) : Continuous fun p : E3 × E3 × E3 => p.2.1 i :=
  (continuous_coord i).comp (continuous_fst.comp continuous_snd)

theorem continuous_thd_coord (i : Fin 3) : Continuous fun p : E3 × E3 × E3 => p.2.2 i :=
  (continuous_coord i).comp (continuous_snd.comp continuous_snd)

theorem IsFrame.abs_coord_le_one {u v w : E3} (h : IsFrame u v w) (i : Fin 3) : |u i| ≤ 1 := by
  have h1 := h.row i i
  rw [ite_eq_left rfl] at h1
  have h2 : u i ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (v i), mul_self_nonneg (w i)]
  exact (sq_le_one_iff_abs_le_one _).mp h2

/-! ### The moment recursion -/

/-- The derivative in `θ` of `(x cos θ + y sin θ)^{n+1} (-x sin θ + y cos θ)`. -/
noncomputable def momChi (n : ℕ) (θ : ℝ) (p : E3 × E3 × E3) : ℝ :=
  ((n : ℝ) + 1) * (Real.cos θ * p.1 0 + Real.sin θ * p.2.1 0) ^ n *
      (-Real.sin θ * p.1 0 + Real.cos θ * p.2.1 0) ^ 2 -
    (Real.cos θ * p.1 0 + Real.sin θ * p.2.1 0) ^ (n + 2)

theorem momChi_zero (n : ℕ) (p : E3 × E3 × E3) :
    momChi n 0 p = ((n : ℝ) + 1) * ((p.1 0) ^ n * (p.2.1 0) ^ 2) - (p.1 0) ^ (n + 2) := by
  simp only [momChi, Real.cos_zero, Real.sin_zero]
  ring

theorem momChi_act (n : ℕ) (θ : ℝ) (p : E3 × E3 × E3) :
    momChi n 0 (act p ![Real.cos θ, Real.sin θ, 0] ![-Real.sin θ, Real.cos θ, 0] ![0, 0, 1]) =
      momChi n θ p := by
  rw [momChi_zero]
  simp only [momChi, act_fst, act_snd_fst, frameVec_vec_apply]
  ring

theorem continuous_momChi (n : ℕ) :
    Continuous fun x : ℝ × (E3 × E3 × E3) => momChi n x.1 x.2 := by
  have h1 : Continuous fun x : ℝ × (E3 × E3 × E3) => x.2.1 0 :=
    (continuous_fst_coord 0).comp continuous_snd
  have h2 : Continuous fun x : ℝ × (E3 × E3 × E3) => x.2.2.1 0 :=
    (continuous_snd_coord 0).comp continuous_snd
  unfold momChi
  fun_prop

theorem integral_momChi_interval (n : ℕ) (p : E3 × E3 × E3) :
    ∫ θ in (0 : ℝ)..2 * π, momChi n θ p = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t : ℝ => (Real.cos t * p.1 0 + Real.sin t * p.2.1 0) ^ (n + 1) *
        (-Real.sin t * p.1 0 + Real.cos t * p.2.1 0)) (momChi n θ p) θ := by
    intro θ _
    have hA : HasDerivAt (fun t : ℝ => Real.cos t * p.1 0 + Real.sin t * p.2.1 0)
        (-Real.sin θ * p.1 0 + Real.cos θ * p.2.1 0) θ :=
      ((Real.hasDerivAt_cos θ).mul_const (p.1 0)).add ((Real.hasDerivAt_sin θ).mul_const (p.2.1 0))
    have hB : HasDerivAt (fun t : ℝ => -Real.sin t * p.1 0 + Real.cos t * p.2.1 0)
        (-Real.cos θ * p.1 0 + -Real.sin θ * p.2.1 0) θ :=
      (((Real.hasDerivAt_sin θ).neg).mul_const (p.1 0)).add
        ((Real.hasDerivAt_cos θ).mul_const (p.2.1 0))
    have h := (hA.fun_pow (n + 1)).fun_mul hB
    convert h using 1
    simp only [momChi, Nat.add_sub_cancel]
    push_cast
    ring
  have hc : Continuous fun θ : ℝ => momChi n θ p := by
    unfold momChi
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 (2 * π))]
  simp

theorem IsHaarFrame.integral_momChi (hρ : IsHaarFrame ρ) (n : ℕ) :
    ∫ p, momChi n 0 p ∂ρ = 0 := by
  have := hρ.isProbabilityMeasure
  have hπ : (2 * π) ≠ 0 := by positivity
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  have hm : Measurable (momChi n 0) :=
    ((continuous_momChi n).comp (Continuous.prodMk_right 0)).measurable
  have hθ : ∀ θ : ℝ, ∫ p, momChi n θ p ∂ρ = ∫ p, momChi n 0 p ∂ρ := by
    intro θ
    rw [← hρ.integral_act (rotCoordFrame01 θ) hm]
    simp only [momChi_act]
  have hint : Integrable (Function.uncurry (momChi n))
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod ρ) :=
    hρ.integrable_prod_of_continuous (continuous_momChi n) 0 (2 * π)
  have swap := integral_integral_swap (μ := volume.restrict (Set.Ioc 0 (2 * π))) (ν := ρ)
    (f := momChi n) hint
  have lhs : ∫ θ in Set.Ioc 0 (2 * π), ∫ p, momChi n θ p ∂ρ = 2 * π * ∫ p, momChi n 0 p ∂ρ := by
    simp only [hθ]
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have rhs : ∫ p, (∫ θ in Set.Ioc 0 (2 * π), momChi n θ p) ∂ρ = 0 := by
    simp only [← intervalIntegral.integral_of_le hle, integral_momChi_interval, integral_zero]
  have key : 2 * π * ∫ p, momChi n 0 p ∂ρ = 0 := by rw [← lhs, swap, rhs]
  exact (mul_eq_zero.mp key).resolve_left hπ

theorem IsHaarFrame.moment_step (hρ : IsHaarFrame ρ) (n : ℕ) :
    ∫ p, (p.1 0) ^ (n + 2) ∂ρ = ((n : ℝ) + 1) * ∫ p, (p.1 0) ^ n * (p.2.1 0) ^ 2 ∂ρ := by
  have h1 := continuous_fst_coord 0
  have h2 := continuous_snd_coord 0
  have i1 : Integrable (fun p : E3 × E3 × E3 => ((n : ℝ) + 1) * ((p.1 0) ^ n * (p.2.1 0) ^ 2)) ρ :=
    hρ.integrable_of_continuous (by fun_prop)
  have i2 : Integrable (fun p : E3 × E3 × E3 => (p.1 0) ^ (n + 2)) ρ :=
    hρ.integrable_of_continuous (by fun_prop)
  have h := hρ.integral_momChi n
  simp only [momChi_zero] at h
  rw [integral_sub i1 i2, integral_const_mul] at h
  linarith

theorem IsHaarFrame.moment_swap (hρ : IsHaarFrame ρ) (n : ℕ) :
    ∫ p, (p.1 0) ^ n * (p.2.2 0) ^ 2 ∂ρ = ∫ p, (p.1 0) ^ n * (p.2.1 0) ^ 2 ∂ρ := by
  have h1 := continuous_fst_coord 0
  have h2 := continuous_snd_coord 0
  have hm : Measurable fun p : E3 × E3 × E3 => (p.1 0) ^ n * (p.2.1 0) ^ 2 :=
    Continuous.measurable (by fun_prop)
  rw [← hρ.integral_act swapCoordFrame hm]
  simp only [act_fst, act_snd_fst, frameVec_vec_apply]
  simp

/-- The moment recursion `(n + 3) m_{n+2} = (n + 1) m_n`. -/
theorem IsHaarFrame.moment_rec (hρ : IsHaarFrame ρ) (n : ℕ) :
    ((n : ℝ) + 3) * ∫ p, (p.1 0) ^ (n + 2) ∂ρ = ((n : ℝ) + 1) * ∫ p, (p.1 0) ^ n ∂ρ := by
  have h1 := continuous_fst_coord 0
  have h2 := continuous_snd_coord 0
  have h3 := continuous_thd_coord 0
  have i1 : Integrable (fun p : E3 × E3 × E3 => (p.1 0) ^ (n + 2)) ρ :=
    hρ.integrable_of_continuous (by fun_prop)
  have i2 : Integrable (fun p : E3 × E3 × E3 => (p.1 0) ^ n * (p.2.1 0) ^ 2) ρ :=
    hρ.integrable_of_continuous (by fun_prop)
  have i3 : Integrable (fun p : E3 × E3 × E3 => (p.1 0) ^ n * (p.2.2 0) ^ 2) ρ :=
    hρ.integrable_of_continuous (by fun_prop)
  have hsum : ∫ p, (p.1 0) ^ n ∂ρ =
      ∫ p, ((p.1 0) ^ (n + 2) + (p.1 0) ^ n * (p.2.1 0) ^ 2 + (p.1 0) ^ n * (p.2.2 0) ^ 2) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [hρ.isFrame] with p hp
    have hr := hp.row 0 0
    rw [ite_eq_left rfl] at hr
    have e : (p.1 0) ^ (n + 2) + (p.1 0) ^ n * (p.2.1 0) ^ 2 + (p.1 0) ^ n * (p.2.2 0) ^ 2 =
        (p.1 0) ^ n * (p.1 0 * p.1 0 + p.2.1 0 * p.2.1 0 + p.2.2 0 * p.2.2 0) := by ring
    rw [e, hr, mul_one]
  rw [integral_add₃ i1 i2 i3, hρ.moment_swap n] at hsum
  have hstep := hρ.moment_step n
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [hsum]
  field_simp
  linear_combination 2 * hstep

theorem IsHaarFrame.moment_one (hρ : IsHaarFrame ρ) : ∫ p, (p.1 0) ∂ρ = 0 := by
  have hm : Measurable fun p : E3 × E3 × E3 => p.1 0 := (continuous_fst_coord 0).measurable
  have h := hρ.integral_act flipCoordFrame hm
  simp only [act_fst, frameVec_vec_apply] at h
  have e : ∫ p : E3 × E3 × E3, (-1 * p.1 0 + 0 * p.2.1 0 + 0 * p.2.2 0) ∂ρ = -∫ p, p.1 0 ∂ρ := by
    rw [← integral_neg]
    congr 1
    funext p
    ring
  rw [e] at h
  linarith

/-! ### Moments of the uniform law on `[-1, 1]` -/

theorem unifMoment_rec (n : ℕ) :
    ((n : ℝ) + 3) * (2⁻¹ * ∫ s in (-1 : ℝ)..1, s ^ (n + 2)) =
      ((n : ℝ) + 1) * (2⁻¹ * ∫ s in (-1 : ℝ)..1, s ^ n) := by
  rw [integral_pow, integral_pow]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The moments of a coordinate of the first vector of a Haar frame are those of the uniform
law on `[-1, 1]`. -/
theorem IsHaarFrame.moment_eq (hρ : IsHaarFrame ρ) :
    ∀ n : ℕ, ∫ p, (p.1 0) ^ n ∂ρ = 2⁻¹ * ∫ s in (-1 : ℝ)..1, s ^ n
  | 0 => by
    have := hρ.isProbabilityMeasure
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      intervalIntegral.integral_const]
    norm_num
  | 1 => by
    simp only [pow_one]
    rw [hρ.moment_one, integral_id]
    norm_num
  | n + 2 => by
    have h := hρ.moment_rec n
    rw [hρ.moment_eq n, ← unifMoment_rec n] at h
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    exact mul_left_cancel₀ h3 h

/-! ### From moments to the law -/

theorem IsHaarFrame.integral_poly_coord (hρ : IsHaarFrame ρ) (P : Polynomial ℝ) :
    ∫ p, P.eval (p.1 0) ∂ρ = 2⁻¹ * ∫ s in (-1 : ℝ)..1, P.eval s := by
  have h1 := continuous_fst_coord 0
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have ip : Integrable (fun x : E3 × E3 × E3 => p.eval (x.1 0)) ρ :=
      hρ.integrable_of_continuous (p.continuous.comp h1)
    have iq : Integrable (fun x : E3 × E3 × E3 => q.eval (x.1 0)) ρ :=
      hρ.integrable_of_continuous (q.continuous.comp h1)
    simp only [Polynomial.eval_add]
    rw [integral_add ip iq, hp, hq,
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)]
    ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, hρ.moment_eq n, intervalIntegral.integral_const_mul]
    ring

/-- **Archimedes' theorem.**  A coordinate of the first vector of a Haar-random frame is
uniformly distributed on `[-1, 1]`. -/
theorem IsHaarFrame.map_coord (hρ : IsHaarFrame ρ) :
    ρ.map (fun p => p.1 0) = (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  have := hρ.isProbabilityMeasure
  have h1 := continuous_fst_coord 0
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    Measure.smul_finite _ (by simp)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hL : ∫ x, f x ∂(ρ.map fun p : E3 × E3 × E3 => p.1 0) = ∫ p, f (p.1 0) ∂ρ :=
    integral_map h1.measurable.aemeasurable f.continuous.aestronglyMeasurable
  have hR : ∫ x, f x ∂((2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      2⁻¹ * ∫ s in (-1 : ℝ)..1, f s := by
    rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simp
  rw [hL, hR]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn
    (ε / 2) (half_pos hε)
  have hfi : Integrable (fun p : E3 × E3 × E3 => f (p.1 0)) ρ :=
    hρ.integrable_of_continuous (f.continuous.comp h1)
  have hPi : Integrable (fun p : E3 × E3 × E3 => P.eval (p.1 0)) ρ :=
    hρ.integrable_of_continuous (P.continuous.comp h1)
  have e1 : ‖∫ p, f (p.1 0) ∂ρ - ∫ p, P.eval (p.1 0) ∂ρ‖ ≤ ε / 2 := by
    rw [← integral_sub hfi hPi]
    have hb : ∀ᵐ p ∂ρ, ‖f (p.1 0) - P.eval (p.1 0)‖ ≤ ε / 2 := by
      filter_upwards [hρ.isFrame] with p hp
      have hm : p.1 0 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hp.abs_coord_le_one 0)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hP _ hm).le
    have h := norm_integral_le_of_norm_le_const hb
    simpa using h
  have e2 : ‖(2⁻¹ * ∫ s in (-1 : ℝ)..1, f s) - 2⁻¹ * ∫ s in (-1 : ℝ)..1, P.eval s‖ ≤ ε / 2 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (f.continuous.intervalIntegrable _ _)
      (P.continuous.intervalIntegrable _ _)]
    have hb : ∀ s ∈ Set.uIoc (-1 : ℝ) 1, ‖f s - P.eval s‖ ≤ ε / 2 := by
      intro s hs
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hP s ⟨hs.1.le, hs.2⟩).le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [norm_mul]
    have h2 : |(1 : ℝ) - -1| = 2 := by norm_num
    rw [h2] at h
    have h3 : ‖(2⁻¹ : ℝ)‖ = 2⁻¹ := by norm_num
    rw [h3]
    linarith
  rw [← hρ.integral_poly_coord P] at e2
  calc dist (∫ p, f (p.1 0) ∂ρ) (2⁻¹ * ∫ s in (-1 : ℝ)..1, f s)
      ≤ dist (∫ p, f (p.1 0) ∂ρ) (∫ p, P.eval (p.1 0) ∂ρ) +
        dist (∫ p, P.eval (p.1 0) ∂ρ) (2⁻¹ * ∫ s in (-1 : ℝ)..1, f s) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (∫ p, P.eval (p.1 0) ∂ρ)]
        exact add_le_add e1 e2
    _ = ε := by ring

/-! ### Matrix entries of a Haar frame -/

/-- For unit coordinate vectors `a, b`, the entry `a · (p b)` of a Haar-random frame `p` has the
same law as the first coordinate of its first vector. -/
theorem IsHaarFrame.map_dot_frameVec (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1)
    (hb : dot b b = 1) :
    ρ.map (fun q => dot a (coords (frameVec q b))) = ρ.map (fun q => q.1 0) := by
  -- right invariance: replace `frameVec q b` by `q.1`
  obtain ⟨b', c', hq⟩ := exists_coordFrame hb
  have hd : Measurable fun x : E3 => dot a (coords x) := by
    have h := continuous_coord
    have : Continuous fun x : E3 => dot a (coords x) := by
      unfold dot coords
      fun_prop
    exact this.measurable
  have e1 : (fun q : E3 × E3 × E3 => dot a (coords (frameVec q b))) =
      ((fun x : E3 => dot a (coords x)) ∘ Prod.fst) ∘ fun q : E3 × E3 × E3 => act q b b' c' := rfl
  rw [e1, ← Measure.map_map (hd.comp measurable_fst) (measurable_act b b' c'), hρ.map_act hq]
  -- left invariance: replace `a · x` by the first coordinate
  obtain ⟨a', a'', hqa⟩ := exists_coordFrame ha
  have hg := isFrame_transp (p := (ofCoords a, ofCoords a', ofCoords a'')) hqa.isFrame
  have hR := hρ.map_eq (frameIso _ hg)
  have hmR : Measurable fun p : E3 × E3 × E3 =>
      (frameIso _ hg p.1, frameIso _ hg p.2.1, frameIso _ hg p.2.2) := by
    have := (frameIso _ hg).continuous.measurable
    fun_prop
  have e2 : ((fun x : E3 => dot a (coords x)) ∘ Prod.fst) =
      (fun q : E3 × E3 × E3 => q.1 0) ∘ fun p : E3 × E3 × E3 =>
        (frameIso _ hg p.1, frameIso _ hg p.2.1, frameIso _ hg p.2.2) := by
    funext p
    simp only [Function.comp_apply, frameIso_apply, frameVec, fromCoord, transp, dot, coords,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofCoords_apply]
    simp
    ring
  rw [e2, ← Measure.map_map (continuous_fst_coord 0).measurable hmR, hR]

/-- The entry `a · (p b)` of a Haar-random frame, `a, b` unit coordinate vectors, is uniformly
distributed on `[-1, 1]`. -/
theorem IsHaarFrame.map_dot_frameVec_eq (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1)
    (hb : dot b b = 1) :
    ρ.map (fun q => dot a (coords (frameVec q b))) =
      (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rw [hρ.map_dot_frameVec ha hb, hρ.map_coord]

end UnitSquare
