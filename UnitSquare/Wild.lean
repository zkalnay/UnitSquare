module

public import UnitSquare.OAI.PlaneSpectrum.Ergodicity

/-!
# Rotation-invariant measures: the part off the continuous characters

This is Lemma 16 of Hoff, Hu and Liu in a form convenient for the proof of Lemma 7.

Let `τ` be a finite measure on a measurable space `X`, invariant under an action `act` of the
algebraic circle group `K`, and `ρ : X → D` a measurable map to the dual `D` of the algebraic
plane which intertwines `act` with the rotation action on `D`.  Let `φ` be a bounded
measurable function on `X` invariant under `act`.  Then for every nonzero algebraic `e`

`∫_{ρ ∉ C} φ(x) · (ρ x)(e) dτ(x) = 0`,

where `C ⊆ D` is the subgroup of continuous characters.

The proof applies the uniqueness theorem for rotation-invariant measures on `D` without mass on
`C` (`OAI.PlaneFiveColor.Spectral.finite_wild_fourier`) to the push-forwards under `ρ` of the
measures with densities `1`, `1 + Re φ` and `1 + Im φ` on `{ρ ∉ C}`.
-/

@[expose] public section

open MeasureTheory
open OAI OAI.PlaneFiveColor.Spectral

namespace UnitSquare

section

variable {X : Type*} [MeasurableSpace X] (τ : Measure X) [IsFiniteMeasure τ]
  (ρ : X → D) (act : K → X → X)

/-- The case of a nonnegative invariant density. -/
theorem integral_density_eval_eq_zero (hρ : Measurable ρ)
    (hact : ∀ u, MeasurePreserving (act u) τ τ) (hequiv : ∀ u x, ρ (act u x) = u • ρ x)
    {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgb : ∀ x, g x ≤ 3)
    (hginv : ∀ u x, g (act u x) = g x) {e : E} (he : e ≠ 0) :
    ∫ x in (ρ ⁻¹' (C : Set D))ᶜ, (g x : ℂ) * (eval e (ρ x) : ℂ) ∂τ = 0 := by
  classical
  have hSm : MeasurableSet (ρ ⁻¹' (C : Set D))ᶜ := (measurableSet_C.preimage hρ).compl
  -- the density
  let G : X → ENNReal := fun x => ENNReal.ofReal ((ρ ⁻¹' (C : Set D))ᶜ.indicator g x)
  have hGm : Measurable G := (hg.indicator hSm).ennreal_ofReal
  have hGle : ∀ x, G x ≤ 3 := by
    intro x
    change ENNReal.ofReal _ ≤ 3
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x ∈ (ρ ⁻¹' (C : Set D))ᶜ
    · rw [Set.indicator_of_mem hx]
      exact hgb x
    · rw [Set.indicator_of_notMem hx]
      norm_num
  have hGinv : ∀ u x, G (act u x) = G x := by
    intro u x
    have hmem : act u x ∈ (ρ ⁻¹' (C : Set D))ᶜ ↔ x ∈ (ρ ⁻¹' (C : Set D))ᶜ := by
      change ¬ (ρ (act u x) ∈ (C : Set D)) ↔ ¬ (ρ x ∈ (C : Set D))
      rw [hequiv]
      refine not_congr (scalar_mem_C_iff (a := kCoeff u) (fun h => ?_) (ρ x))
      have h1 : ‖(u.val : ℂ)‖ = 1 := Circle.norm_coe _
      have h2 : (u.val : ℂ) = 0 := congrArg Subtype.val h
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    change ENNReal.ofReal _ = ENNReal.ofReal _
    by_cases hx : x ∈ (ρ ⁻¹' (C : Set D))ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx), hginv]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.mp h))]
  let m : Measure X := τ.withDensity G
  have hmfin : IsFiniteMeasure m := by
    refine ⟨?_⟩
    change τ.withDensity G Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x, G x ∂τ ≤ ∫⁻ _, 3 ∂τ := lintegral_mono hGle
      _ = 3 * τ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (measure_lt_top τ _)
  have hminv : ∀ u, m.map (act u) = m := by
    intro u
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply (hact u).measurable hB]
    change τ.withDensity G (act u ⁻¹' B) = τ.withDensity G B
    rw [withDensity_apply _ ((hact u).measurable hB), withDensity_apply _ hB,
      ← (hact u).setLIntegral_comp_preimage hB hGm]
    simp only [hGinv]
  -- the push-forward is a wild measure
  have hwild : IsWild (m.map ρ) := by
    refine ⟨fun u => ⟨(continuous_scalar (kCoeff u)).measurable, ?_⟩, ?_⟩
    · have e1 : (fun d : D => u • d) ∘ ρ = ρ ∘ act u := by
        funext x
        exact (hequiv u x).symm
      have hsm : Measurable (fun d : D => u • d) := (continuous_scalar (kCoeff u)).measurable
      rw [Measure.map_map hsm hρ, e1, ← Measure.map_map hρ (hact u).measurable, hminv u]
    · rw [Measure.map_apply hρ measurableSet_C]
      change τ.withDensity G (ρ ⁻¹' (C : Set D)) = 0
      rw [withDensity_apply _ (measurableSet_C.preimage hρ)]
      refine (setLIntegral_congr_fun (measurableSet_C.preimage hρ) (fun x hx => ?_)).trans
        (lintegral_zero)
      change ENNReal.ofReal _ = 0
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), ENNReal.ofReal_zero]
  have hfin2 : IsFiniteMeasure (m.map ρ) := Measure.isFiniteMeasure_map m ρ
  have h0 := finite_wild_fourier (m.map ρ) hwild e he
  rw [integral_map hρ.aemeasurable (measurable_eval_coe e).aestronglyMeasurable] at h0
  change ∫ x, (eval e (ρ x) : ℂ) ∂(τ.withDensity G) = 0 at h0
  rw [integral_withDensity_eq_integral_toReal_smul hGm
    (Filter.Eventually.of_forall fun x => lt_of_le_of_lt (hGle x) (by norm_num))] at h0
  rw [← integral_indicator hSm, ← h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (ρ ⁻¹' (C : Set D))ᶜ.indicator (fun x => (g x : ℂ) * (eval e (ρ x) : ℂ)) x =
    (ENNReal.ofReal ((ρ ⁻¹' (C : Set D))ᶜ.indicator g x)).toReal • (eval e (ρ x) : ℂ)
  by_cases hx : x ∈ (ρ ⁻¹' (C : Set D))ᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.toReal_ofReal (hg0 x),
      Complex.real_smul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero,
      ENNReal.toReal_zero, zero_smul]

/-- **Lemma 16 of Hoff, Hu and Liu.**  The part of a rotation-invariant measure off the
continuous characters has no Fourier coefficients at nonzero points, even against a bounded
invariant factor. -/
theorem integral_compl_eval_eq_zero (hρ : Measurable ρ)
    (hact : ∀ u, MeasurePreserving (act u) τ τ) (hequiv : ∀ u x, ρ (act u x) = u • ρ x)
    {φ : X → ℂ} (hφ : Measurable φ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1)
    (hφinv : ∀ u x, φ (act u x) = φ x) {e : E} (he : e ≠ 0) :
    ∫ x in (ρ ⁻¹' (C : Set D))ᶜ, φ x * (eval e (ρ x) : ℂ) ∂τ = 0 := by
  have hre : ∀ x, |(φ x).re| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (hφ1 x)
  have him : ∀ x, |(φ x).im| ≤ 1 := fun x => (Complex.abs_im_le_norm _).trans (hφ1 x)
  have h1 := integral_density_eval_eq_zero τ ρ act hρ hact hequiv (g := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => by norm_num) (fun _ _ => rfl) he
  have h2 := integral_density_eval_eq_zero τ ρ act hρ hact hequiv (g := fun x => 1 + (φ x).re)
    (measurable_const.add (Complex.measurable_re.comp hφ))
    (fun x => by linarith [(abs_le.mp (hre x)).1]) (fun x => by linarith [(abs_le.mp (hre x)).2])
    (fun u x => by rw [hφinv]) he
  have h3 := integral_density_eval_eq_zero τ ρ act hρ hact hequiv (g := fun x => 1 + (φ x).im)
    (measurable_const.add (Complex.measurable_im.comp hφ))
    (fun x => by linarith [(abs_le.mp (him x)).1]) (fun x => by linarith [(abs_le.mp (him x)).2])
    (fun u x => by rw [hφinv]) he
  -- integrability of bounded measurable functions
  have hint : ∀ ψ : X → ℂ, Measurable ψ → (∀ x, ‖ψ x‖ ≤ 3) →
      Integrable (fun x => ψ x * (eval e (ρ x) : ℂ)) (τ.restrict (ρ ⁻¹' (C : Set D))ᶜ) := by
    intro ψ hψ hb
    refine Integrable.of_bound
      ((hψ.mul ((measurable_eval_coe e).comp hρ)).aestronglyMeasurable) 3
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact hb x
  have i1 := hint (fun _ => 1) measurable_const (fun _ => by simp)
  have i2 := hint (fun x => ((φ x).re : ℂ)) (Complex.measurable_ofReal.comp
    (Complex.measurable_re.comp hφ)) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [hre x])
  have i3 := hint (fun x => ((φ x).im : ℂ)) (Complex.measurable_ofReal.comp
    (Complex.measurable_im.comp hφ)) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [him x])
  have e2 : ∫ x in (ρ ⁻¹' (C : Set D))ᶜ, ((φ x).re : ℂ) * (eval e (ρ x) : ℂ) ∂τ = 0 := by
    have h := h2
    simp only [Complex.ofReal_add, Complex.ofReal_one, add_mul] at h
    rw [integral_add (by simpa using i1) i2] at h
    simp only [Complex.ofReal_one] at h1
    rw [h1, zero_add] at h
    exact h
  have e3 : ∫ x in (ρ ⁻¹' (C : Set D))ᶜ, ((φ x).im : ℂ) * (eval e (ρ x) : ℂ) ∂τ = 0 := by
    have h := h3
    simp only [Complex.ofReal_add, Complex.ofReal_one, add_mul] at h
    rw [integral_add (by simpa using i1) i3] at h
    simp only [Complex.ofReal_one] at h1
    rw [h1, zero_add] at h
    exact h
  have e4 : ∀ x, φ x * (eval e (ρ x) : ℂ) = ((φ x).re : ℂ) * (eval e (ρ x) : ℂ) +
      Complex.I * (((φ x).im : ℂ) * (eval e (ρ x) : ℂ)) := by
    intro x
    conv_lhs => rw [← Complex.re_add_im (φ x)]
    ring
  simp only [e4]
  rw [integral_add i2 (i3.const_mul Complex.I), integral_const_mul, e2, e3, mul_zero, add_zero]

end

end UnitSquare
