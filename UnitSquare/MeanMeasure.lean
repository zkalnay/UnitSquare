module

public import UnitSquare.Means
public import Mathlib

/-!
# Averaging the push-forwards of a measure with a mean

Let `μ` be a finite measure on a compact Hausdorff space `X`, `a i : X → X` (`i : I`) continuous
maps and `Λ` a mean on `I`.  The functional `f ↦ Λ (i ↦ ∫ f ∘ a i dμ)` on `C(X)` is positive, so
by the Riesz–Markov theorem it is integration against a measure `meanMeasure`: the "`Λ`-average
of the push-forwards `(a i)_* μ`".

This replaces, in the proof of Lemma 18 of Hoff, Hu and Liu, the weak limit of averages over a
Følner sequence.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory

namespace UnitSquare

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]
variable {I : Type*} {Λ : (I → ℝ) → ℝ} (hΛ : IsMean Λ) (a : I → X → X)
  (ha : ∀ i, Continuous (a i)) (μ : Measure X) [IsFiniteMeasure μ]

omit [T2Space X] in
theorem integrable_comp_of_continuous {f : X → ℝ} (hf : Continuous f) {b : X → X}
    (hb : Continuous b) : Integrable (fun x => f (b x)) μ :=
  (hf.comp hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X] in
theorem bddFun_integral_comp (f : C(X, ℝ)) : BddFun fun i => ∫ x, f (a i x) ∂μ := by
  refine ⟨‖f‖ * μ.real Set.univ, fun i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f (a i x))

/-- The positive functional `f ↦ Λ (i ↦ ∫ f ∘ a i dμ)`. -/
noncomputable def meanFunctional : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ where
  toFun f := Λ fun i => ∫ x, f (a i x) ∂μ
  map_add' f g := by
    have e : (fun i => ∫ x, (f + g) (a i x) ∂μ) =
        fun i => (∫ x, f (a i x) ∂μ) + ∫ x, g (a i x) ∂μ := by
      funext i
      exact integral_add (integrable_comp_of_continuous μ f.continuous (ha i))
        (integrable_comp_of_continuous μ g.continuous (ha i))
    rw [e]
    exact hΛ.add _ _ (bddFun_integral_comp a μ f.toContinuousMap)
      (bddFun_integral_comp a μ g.toContinuousMap)
  map_smul' c f := by
    have e : (fun i => ∫ x, (c • f) (a i x) ∂μ) = fun i => c * ∫ x, f (a i x) ∂μ := by
      funext i
      exact integral_const_mul c _
    rw [e]
    exact hΛ.smul c _ (bddFun_integral_comp a μ f.toContinuousMap)
  monotone' f g hfg := by
    refine hΛ.mono (bddFun_integral_comp a μ f.toContinuousMap)
      (bddFun_integral_comp a μ g.toContinuousMap) fun i => ?_
    exact integral_mono (integrable_comp_of_continuous μ f.continuous (ha i))
      (integrable_comp_of_continuous μ g.continuous (ha i)) fun x => hfg (a i x)

/-- The `Λ`-average of the push-forwards of `μ` under the maps `a i`. -/
noncomputable def meanMeasure : Measure X := RealRMK.rieszMeasure (meanFunctional hΛ a ha μ)

instance : IsFiniteMeasure (meanMeasure hΛ a ha μ) := by
  dsimp [meanMeasure]
  infer_instance

instance : (meanMeasure hΛ a ha μ).Regular := by
  dsimp [meanMeasure]
  infer_instance

theorem integral_meanMeasure (f : C(X, ℝ)) :
    ∫ x, f x ∂(meanMeasure hΛ a ha μ) = Λ fun i => ∫ x, f (a i x) ∂μ :=
  RealRMK.integral_rieszMeasure (meanFunctional hΛ a ha μ)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

theorem meanMeasure_real_univ : (meanMeasure hΛ a ha μ).real Set.univ = μ.real Set.univ := by
  have h := integral_meanMeasure hΛ a ha μ (1 : C(X, ℝ))
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  exact hΛ.const _

/-- If the maps `a i` are permuted by composition with `b`, compatibly with an invariance of the
mean, the averaged measure is invariant under `b`. -/
theorem meanMeasure_map_eq [SecondCountableTopology X] {b : X → X} (hb : Continuous b)
    (σ : I → I) (hσ : ∀ i x, b (a i x) = a (σ i) x)
    (hinv : ∀ F : I → ℝ, BddFun F → Λ (fun i => F (σ i)) = Λ F) :
    (meanMeasure hΛ a ha μ).map b = meanMeasure hΛ a ha μ := by
  have : IsFiniteMeasure ((meanMeasure hΛ a ha μ).map b) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have e1 : ∫ x, f x ∂(meanMeasure hΛ a ha μ).map b = ∫ x, f (b x) ∂meanMeasure hΛ a ha μ :=
    integral_map hb.aemeasurable f.continuous.aestronglyMeasurable
  rw [e1]
  have h1 := integral_meanMeasure hΛ a ha μ (f.toContinuousMap.comp ⟨b, hb⟩)
  have h2 := integral_meanMeasure hΛ a ha μ f.toContinuousMap
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    CompactlySupportedContinuousMap.coe_toContinuousMap] at h1 h2
  rw [h1, h2]
  simp only [hσ]
  exact hinv _ (bddFun_integral_comp a μ f.toContinuousMap)

/-- A quantity preserved by all the maps `a i` has the same law under the averaged measure. -/
theorem meanMeasure_map_of_invariant [SecondCountableTopology X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {r : X → Y} (hr : Continuous r) (hra : ∀ i x, r (a i x) = r x) :
    (meanMeasure hΛ a ha μ).map r = μ.map r := by
  have : IsFiniteMeasure ((meanMeasure hΛ a ha μ).map r) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μ.map r) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have e1 : ∫ y, f y ∂(meanMeasure hΛ a ha μ).map r = ∫ x, f (r x) ∂meanMeasure hΛ a ha μ :=
    integral_map hr.aemeasurable f.continuous.aestronglyMeasurable
  have e2 : ∫ y, f y ∂μ.map r = ∫ x, f (r x) ∂μ :=
    integral_map hr.aemeasurable f.continuous.aestronglyMeasurable
  rw [e1, e2]
  have h1 := integral_meanMeasure hΛ a ha μ (f.toContinuousMap.comp ⟨r, hr⟩)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    CompactlySupportedContinuousMap.coe_toContinuousMap] at h1
  rw [h1]
  simp only [hra]
  exact hΛ.const _

end

end UnitSquare
