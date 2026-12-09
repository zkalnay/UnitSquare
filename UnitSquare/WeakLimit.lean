module

public import UnitSquare.InvariantLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak limits of spectral measures

A spectral measure of Proposition 8 is a probability measure on `[0, ∞]`; throughout the
project it is represented by its part `ν` on `[0, ∞)`, a measure on `ℝ` with `ν (-∞, 0) = 0`
and `ν ℝ ≤ 1`, the remaining mass sitting at `∞`, where the kernels `sinc(t h)`, `h > 0`,
vanish.

`exists_weak_limit`: along any ultrafilter, such measures converge to a measure of the same
kind, in the sense that `∫ sinc(t h) dν(t)` converges for every `h > 0`.  This is the weak
compactness of the probability measures on the compact space `[0, ∞]`
(`ℝ≥0∞`, Mathlib's `CompactSpace (ProbabilityMeasure _)`), applied to the kernels
`sincTop h`, which are continuous on `[0, ∞]`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace UnitSquare

theorem abs_sinc_le_inv {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ 1 / |x| := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)

/-- The kernel `t ↦ sinc(t h)` on `[0, ∞]`, with value `0` at `∞`. -/
noncomputable def sincTop (h : ℝ) (t : ℝ≥0∞) : ℝ := if t = ⊤ then 0 else Real.sinc (t.toReal * h)

theorem sincTop_top (h : ℝ) : sincTop h ⊤ = 0 := by simp [sincTop]

theorem sincTop_of_ne_top (h : ℝ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    sincTop h t = Real.sinc (t.toReal * h) := by simp [sincTop, ht]

theorem abs_sincTop_le (h : ℝ) (t : ℝ≥0∞) : |sincTop h t| ≤ 1 := by
  by_cases ht : t = ⊤
  · rw [ht, sincTop_top]
    norm_num
  · rw [sincTop_of_ne_top h ht]
    exact Real.abs_sinc_le_one _

theorem continuous_sincTop {h : ℝ} (hh : 0 < h) : Continuous (sincTop h) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = ⊤
  · subst ht
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hmem : Set.Ioi (ENNReal.ofReal (1 / (ε * h))) ∈ 𝓝 (⊤ : ℝ≥0∞) :=
      Ioi_mem_nhds ENNReal.ofReal_lt_top
    filter_upwards [hmem] with s hs
    rw [sincTop_top, Real.dist_eq, sub_zero]
    by_cases hs' : s = ⊤
    · rw [hs', sincTop_top, abs_zero]
      exact hε
    · have h1 : 1 / (ε * h) < s.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hs').mp hs
      have hpos : 0 < s.toReal := lt_trans (by positivity) h1
      have hx : s.toReal * h ≠ 0 := (mul_pos hpos hh).ne'
      rw [sincTop_of_ne_top h hs']
      calc |Real.sinc (s.toReal * h)| ≤ 1 / |s.toReal * h| := abs_sinc_le_inv hx
        _ = 1 / (s.toReal * h) := by rw [abs_of_pos (mul_pos hpos hh)]
        _ < ε := by
          rw [div_lt_iff₀ (mul_pos hpos hh)]
          rw [div_lt_iff₀ (by positivity)] at h1
          nlinarith
  · have hev : sincTop h =ᶠ[𝓝 t] fun s => Real.sinc (s.toReal * h) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact sincTop_of_ne_top h hs
    refine ContinuousAt.congr ?_ hev.symm
    exact Real.continuous_sinc.continuousAt.comp
      ((ENNReal.continuousAt_toReal ht).mul continuousAt_const)

/-- The kernel as a bounded continuous function on `[0, ∞]`. -/
noncomputable def sincTopB (h : ℝ) (hh : 0 < h) : BoundedContinuousFunction ℝ≥0∞ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (sincTop h) (continuous_sincTop hh) 1
    (fun t => by rw [Real.norm_eq_abs]; exact abs_sincTop_le h t)

theorem sincTopB_apply (h : ℝ) (hh : 0 < h) (t : ℝ≥0∞) : sincTopB h hh t = sincTop h t := rfl

/-- A sub-probability measure on `[0, ∞)` as a probability measure on `[0, ∞]`: the missing
mass is put at `∞`. -/
noncomputable def toTop (ν : Measure ℝ) : Measure ℝ≥0∞ :=
  ν.map ENNReal.ofReal + (1 - ν Set.univ) • Measure.dirac ⊤

theorem isProbabilityMeasure_toTop {ν : Measure ℝ} (h1 : ν Set.univ ≤ 1) :
    IsProbabilityMeasure (toTop ν) := by
  constructor
  simp only [toTop, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hd : (Measure.dirac (⊤ : ℝ≥0∞)) Set.univ = 1 := measure_univ
  rw [Measure.map_apply ENNReal.measurable_ofReal MeasurableSet.univ, Set.preimage_univ, hd,
    mul_one]
  exact add_tsub_cancel_of_le h1

theorem integral_toTop {ν : Measure ℝ} (h0 : ν (Set.Iio 0) = 0) (h1 : ν Set.univ ≤ 1) {h : ℝ}
    (hh : 0 < h) : ∫ t, sincTop h t ∂(toTop ν) = ∫ t, Real.sinc (t * h) ∂ν := by
  have hfin : IsFiniteMeasure ν := ⟨lt_of_le_of_lt h1 ENNReal.one_lt_top⟩
  have hfin2 : IsFiniteMeasure ((1 - ν Set.univ) • Measure.dirac (⊤ : ℝ≥0∞)) :=
    Measure.smul_finite _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have i1 : Integrable (sincTop h) (ν.map ENNReal.ofReal) := (sincTopB h hh).integrable _
  have i2 : Integrable (sincTop h) ((1 - ν Set.univ) • Measure.dirac (⊤ : ℝ≥0∞)) :=
    (sincTopB h hh).integrable _
  rw [toTop, integral_add_measure i1 i2, integral_smul_measure, integral_dirac, sincTop_top,
    smul_zero, add_zero,
    integral_map ENNReal.measurable_ofReal.aemeasurable
      (continuous_sincTop hh).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with t ht
  have ht0 : 0 ≤ t := not_lt.mp ht
  rw [sincTop_of_ne_top h ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht0]

/-- **Weak compactness of spectral measures.** -/
theorem exists_weak_limit {I : Type*} (𝒰 : Ultrafilter I) (ν : I → Measure ℝ)
    (h0 : ∀ i, ν i (Set.Iio 0) = 0) (h1 : ∀ i, ν i Set.univ ≤ 1) :
    ∃ ν' : Measure ℝ, ν' (Set.Iio 0) = 0 ∧ ν' Set.univ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → Tendsto (fun i => ∫ t, Real.sinc (t * h) ∂(ν i)) 𝒰
        (𝓝 (∫ t, Real.sinc (t * h) ∂ν')) := by
  let κ : I → ProbabilityMeasure ℝ≥0∞ :=
    fun i => ⟨toTop (ν i), isProbabilityMeasure_toTop (h1 i)⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ProbabilityMeasure ℝ≥0∞, Tendsto κ 𝒰 (𝓝 κ') := by
    refine ⟨(𝒰.map κ).lim, ?_⟩
    have h := Ultrafilter.le_nhds_lim (𝒰.map κ)
    rwa [Ultrafilter.coe_map] at h
  have hms : MeasurableSet {t : ℝ≥0∞ | t ≠ ⊤} := (measurableSet_singleton ⊤).compl
  refine ⟨((κ' : Measure ℝ≥0∞).restrict {t | t ≠ ⊤}).map ENNReal.toReal, ?_, ?_, ?_⟩
  · rw [Measure.map_apply ENNReal.measurable_toReal measurableSet_Iio]
    have e : ENNReal.toReal ⁻¹' Set.Iio 0 = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ENNReal.toReal_nonneg
    rw [e, measure_empty]
  · rw [Measure.map_apply ENNReal.measurable_toReal MeasurableSet.univ, Set.preimage_univ]
    exact (Measure.restrict_apply_le _ _).trans prob_le_one
  · intro h hh
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hκ') (sincTopB h hh)
    have e1 : ∀ i, ∫ t, sincTopB h hh t ∂(κ i : Measure ℝ≥0∞) =
        ∫ t, Real.sinc (t * h) ∂(ν i) := fun i => integral_toTop (h0 i) (h1 i) hh
    have e2 : ∫ t, sincTopB h hh t ∂(κ' : Measure ℝ≥0∞) =
        ∫ t, Real.sinc (t * h)
          ∂(((κ' : Measure ℝ≥0∞).restrict {t | t ≠ ⊤}).map ENNReal.toReal) := by
      have hsm : AEStronglyMeasurable (fun t : ℝ => Real.sinc (t * h))
          (((κ' : Measure ℝ≥0∞).restrict {t | t ≠ ⊤}).map ENNReal.toReal) :=
        (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      rw [integral_map (f := fun t : ℝ => Real.sinc (t * h))
        ENNReal.measurable_toReal.aemeasurable hsm]
      have e3 : ∫ t in {t : ℝ≥0∞ | t ≠ ⊤}, sincTop h t ∂(κ' : Measure ℝ≥0∞) =
          ∫ t, sincTop h t ∂(κ' : Measure ℝ≥0∞) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          have : t = ⊤ := not_not.mp ht
          rw [this, sincTop_top]
      show ∫ t, sincTop h t ∂(κ' : Measure ℝ≥0∞) = _
      rw [← e3]
      exact setIntegral_congr_fun hms fun t ht => sincTop_of_ne_top h ht
    simp only [e1] at h2
    rwa [e2] at h2

end UnitSquare
