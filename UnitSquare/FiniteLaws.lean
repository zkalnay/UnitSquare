module

public import UnitSquare.Mixture
public import UnitSquare.Part2

/-!
# Proposition 10, Steps 2–5: from laws on finite sets of points to a stationary law

`IsLawOn ν J P` says that `P` is a law of random colourings which, as far as the finite set of
points `J` is concerned, avoids every unit square and has the radial pair correlations
`E[s_x s_y] = ∫ sinc(t|x - y|) dν(t)`.  `FiniteLaws` is the statement that an avoiding colouring
yields such a law for every finite `J` (with one `ν`); this is Step 1 of the proof of
Proposition 10, and it is where Proposition 8 enters.

This file proves `stationaryLaw_of_finiteLaws : FiniteLaws → StationaryLaw`:

* **Step 2** (`exists_preLaw`): a mixture of the laws on finite sets along an ultrafilter on
  the finite sets gives one law which avoids every fixed unit square and has the pair
  correlations at all points;
* **Step 3** (`exists_invariant_preLaw`): averaging its translates with an invariant mean on
  `ℝ³` makes it translation invariant; exchanging the colours with probability `1/2` makes it
  invariant under the exchange (`isRadialLaw_of_preLaw`);
* **Steps 4–5** are contained in `exists_mixture` (Kolmogorov's extension theorem instead of
  the Riesz–Markov theorem on the compact product).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-- `P` is a law of random colourings which avoids the unit squares with vertices in `J` and
has radial pair correlations on `J`. -/
structure IsLawOn (ν : Measure ℝ) (J : Finset E3) (P : Measure (E3 → Bool)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  avoids : ∀ x u v : E3, x ∈ J → x + u ∈ J → x + v ∈ J → x + u + v ∈ J →
    ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → ∀ᵐ ω ∂P, ¬Mono ω x u v
  corr : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
    ∫ ω, spin (ω x) * spin (ω y) ∂P = ∫ t, Real.sinc (t * dist x y) ∂ν

/-- **Proposition 10, Step 1** as a proposition: an avoiding colouring yields, for every finite
set of points, a law of colourings of that set avoiding its unit squares and with the radial
pair correlations of Proposition 8. -/
def FiniteLaws : Prop :=
  (∃ c : E3 → Bool, Avoids c) → ∃ ν : Measure ℝ, ν (Set.Iio 0) = 0 ∧ ν Set.univ ≤ 1 ∧
    ∀ J : Finset E3, ∃ P : Measure (E3 → Bool), IsLawOn ν J P

/-- A law of random colourings which avoids every fixed unit square and has radial pair
correlations, stated through the probabilities of events. -/
structure IsPreLaw (ν : Measure ℝ) (P : Measure (E3 → Bool)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  mono_null : ∀ x u v : E3, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → P.real {ω | Mono ω x u v} = 0
  ne_prob : ∀ x y : E3, x ≠ y →
    P.real {ω | ω x ≠ ω y} = (1 - ∫ t, Real.sinc (t * dist x y) ∂ν) / 2

/-! ### Events -/

theorem dependsOn_mono (x u v : E3) :
    DependsOn (fun ω : E3 → Bool => ω ∈ {ω : E3 → Bool | Mono ω x u v})
      ({x, x + u, x + v, x + u + v} : Set E3) := by
  intro ω ω' h
  have h0 := h x (by simp)
  have h1 := h (x + u) (by simp)
  have h2 := h (x + v) (by simp)
  have h3 := h (x + u + v) (by simp)
  show (Mono ω x u v) = (Mono ω' x u v)
  simp only [Mono, h0, h1, h2, h3]

theorem dependsOn_ne (x y : E3) :
    DependsOn (fun ω : E3 → Bool => ω ∈ {ω : E3 → Bool | ω x ≠ ω y}) ({x, y} : Set E3) := by
  intro ω ω' h
  have h0 := h x (by simp)
  have h1 := h y (by simp)
  show (ω x ≠ ω y) = (ω' x ≠ ω' y)
  rw [h0, h1]

theorem measurableSet_mono_event (x u v : E3) : MeasurableSet {ω : E3 → Bool | Mono ω x u v} :=
  measurableSet_of_dependsOn_finite (Set.toFinite _) (dependsOn_mono x u v)

theorem measurableSet_ne_event (x y : E3) : MeasurableSet {ω : E3 → Bool | ω x ≠ ω y} :=
  measurableSet_of_dependsOn_finite (Set.toFinite _) (dependsOn_ne x y)

/-- The pair correlation in terms of the probability of disagreement. -/
theorem integral_spin_mul (μ : Measure (E3 → Bool)) [IsProbabilityMeasure μ] (x y : E3) :
    ∫ ω, spin (ω x) * spin (ω y) ∂μ = 1 - 2 * μ.real {ω | ω x ≠ ω y} := by
  have e : ∀ ω : E3 → Bool, spin (ω x) * spin (ω y) =
      1 - 2 * Set.indicator {ω : E3 → Bool | ω x ≠ ω y} (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : ω x = ω y
    · have hn : ω ∉ {ω : E3 → Bool | ω x ≠ ω y} := fun h' => h' h
      rw [Set.indicator_of_notMem hn, h]
      rcases spin_cases (ω y) with h1 | h1 <;> rw [h1] <;> norm_num
    · have hm : ω ∈ {ω : E3 → Bool | ω x ≠ ω y} := h
      rw [Set.indicator_of_mem hm]
      have hxy : spin (ω x) = -spin (ω y) := by
        revert h
        cases ω x <;> cases ω y <;> simp [spin]
      rw [hxy]
      rcases spin_cases (ω y) with h1 | h1 <;> rw [h1] <;> norm_num
  have i1 : Integrable (fun ω : E3 → Bool =>
      2 * Set.indicator {ω : E3 → Bool | ω x ≠ ω y} (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_ne_event x y)).const_mul 2
  simp only [e]
  rw [integral_sub (integrable_const 1) i1, integral_const_mul,
    integral_indicator_const _ (measurableSet_ne_event x y)]
  simp

theorem measureReal_eq_zero_of_ae {μ : Measure (E3 → Bool)} {A : Set (E3 → Bool)}
    (h : ∀ᵐ ω ∂μ, ω ∉ A) : μ.real A = 0 := by
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr h, ENNReal.toReal_zero]

/-! ### Step 2: one law for all points -/

theorem exists_preLaw {ν : Measure ℝ} (hfin : ∀ J : Finset E3, ∃ P, IsLawOn ν J P) :
    ∃ P : Measure (E3 → Bool), IsPreLaw ν P := by
  classical
  choose PJ hlaw using hfin
  have hprob : ∀ J, IsProbabilityMeasure (PJ J) := fun J => (hlaw J).isProbabilityMeasure
  let 𝒰 : Ultrafilter (Finset E3) := Ultrafilter.of atTop
  obtain ⟨P, hP, hmix⟩ := exists_mixture_finite (isMean_umean 𝒰) PJ
  have hev : ∀ W : Finset E3, ∀ᶠ J in (𝒰 : Filter (Finset E3)), W ⊆ J := fun W =>
    (Ultrafilter.of_le atTop) (eventually_ge_atTop W)
  refine ⟨P, ⟨hP, ?_, ?_⟩⟩
  · intro x u v hu hv huv
    rw [hmix _ (Set.toFinite _) _ (dependsOn_mono x u v)]
    refine umean_eq_of_eventually ((hev {x, x + u, x + v, x + u + v}).mono fun J hJ => ?_)
    exact measureReal_eq_zero_of_ae ((hlaw J).avoids x u v (hJ (by simp)) (hJ (by simp))
      (hJ (by simp)) (hJ (by simp)) hu hv huv)
  · intro x y hxy
    rw [hmix _ (Set.toFinite _) _ (dependsOn_ne x y)]
    refine umean_eq_of_eventually ((hev {x, y}).mono fun J hJ => ?_)
    have h1 := integral_spin_mul (PJ J) x y
    rw [(hlaw J).corr x (hJ (by simp)) y (hJ (by simp)) hxy] at h1
    linarith

/-! ### Step 3: translation invariance -/

theorem shift_shift (s t : E3) (ω : E3 → Bool) : shift s (shift t ω) = shift (t + s) ω := by
  funext y
  simp only [shift]
  congr 1
  abel

theorem shift_preimage_mono (t x u v : E3) :
    shift t ⁻¹' {ω : E3 → Bool | Mono ω x u v} = {ω | Mono ω (x + t) u v} := by
  have e1 : x + u + t = x + t + u := add_right_comm x u t
  have e2 : x + v + t = x + t + v := add_right_comm x v t
  have e3 : x + u + v + t = x + t + u + v := by abel
  ext ω
  show (ω (x + u + t) = ω (x + t) ∧ ω (x + v + t) = ω (x + t) ∧ ω (x + u + v + t) = ω (x + t)) ↔
    Mono ω (x + t) u v
  rw [e1, e2, e3]
  rfl

theorem dependsOn_shift_preimage {s : E3} {W : Set E3} {A : Set (E3 → Bool)}
    (hA : DependsOn (fun ω => ω ∈ A) W) :
    DependsOn (fun ω => ω ∈ shift s ⁻¹' A) ((fun w => w + s) '' W) := by
  intro ω ω' h
  exact hA (x := shift s ω) (y := shift s ω') fun w hw => h (w + s) ⟨w, hw, rfl⟩

theorem exists_invariant_preLaw {ν : Measure ℝ} {P0 : Measure (E3 → Bool)}
    (h0 : IsPreLaw ν P0) :
    ∃ P : Measure (E3 → Bool), IsPreLaw ν P ∧ ∀ s : E3, P.map (shift s) = P := by
  have := h0.isProbabilityMeasure
  obtain ⟨M, hM, hMinv⟩ := exists_invariant_mean E3
  have hprob : ∀ t : E3, IsProbabilityMeasure (P0.map (shift t)) := fun t =>
    (Measure.isProbabilityMeasure_map_iff (measurable_shift t).aemeasurable).mpr inferInstance
  obtain ⟨P, hP, hmix⟩ := exists_mixture_finite hM (fun t : E3 => P0.map (shift t))
  refine ⟨P, ⟨hP, ?_, ?_⟩, ?_⟩
  · intro x u v hu hv huv
    rw [hmix _ (Set.toFinite _) _ (dependsOn_mono x u v)]
    have e : (fun t : E3 => (P0.map (shift t)).real {ω | Mono ω x u v}) = fun _ => 0 := by
      funext t
      rw [map_measureReal_apply (measurable_shift t) (measurableSet_mono_event x u v),
        shift_preimage_mono, h0.mono_null (x + t) u v hu hv huv]
    rw [e, hM.zero]
  · intro x y hxy
    rw [hmix _ (Set.toFinite _) _ (dependsOn_ne x y)]
    have e : (fun t : E3 => (P0.map (shift t)).real {ω | ω x ≠ ω y}) =
        fun _ => (1 - ∫ t, Real.sinc (t * dist x y) ∂ν) / 2 := by
      funext t
      rw [map_measureReal_apply (measurable_shift t) (measurableSet_ne_event x y)]
      have h1 := h0.ne_prob (x + t) (y + t) (fun h => hxy (add_right_cancel h))
      rw [dist_add_right] at h1
      exact h1
    rw [e, hM.const]
  · intro s
    have hps : IsProbabilityMeasure (P.map (shift s)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shift s).aemeasurable).mpr hP
    refine measure_ext_of_finite_dim fun W S => ?_
    have hA := dependsOn_restrict_preimage W S
    have hAm := measurableSet_of_dependsOn hA
    rw [Measure.map_apply (measurable_shift s) hAm]
    have h1 : P.real (shift s ⁻¹' (W.restrict ⁻¹' S)) = P.real (W.restrict ⁻¹' S) := by
      rw [hmix _ ((W.finite_toSet).image _) _ (dependsOn_shift_preimage hA),
        hmix _ W.finite_toSet _ hA]
      have e : ∀ t : E3, (P0.map (shift t)).real (shift s ⁻¹' (W.restrict ⁻¹' S)) =
          (P0.map (shift (t + s))).real (W.restrict ⁻¹' S) := by
        intro t
        rw [map_measureReal_apply (measurable_shift t) (hAm.preimage (measurable_shift s)),
          map_measureReal_apply (measurable_shift (t + s)) hAm]
        congr 1
        ext ω
        simp only [Set.mem_preimage, shift_shift]
      simp only [e]
      exact hMinv (fun t' : E3 => (P0.map (shift t')).real (W.restrict ⁻¹' S))
        (BddFun.of_measureReal _ _) s
    rw [measureReal_def, measureReal_def] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1

/-! ### Exchanging the colours -/

/-- Exchange of the two colours. -/
def swapC (ω : E3 → Bool) : E3 → Bool := fun x => !ω x

theorem measurable_swapC : Measurable swapC :=
  measurable_pi_iff.mpr fun x => (Measurable.of_discrete (f := not)).comp (measurable_pi_apply x)

theorem swapC_preimage_mono (x u v : E3) :
    swapC ⁻¹' {ω : E3 → Bool | Mono ω x u v} = {ω | Mono ω x u v} := by
  ext ω
  show Mono (swapC ω) x u v ↔ Mono ω x u v
  simp [Mono, swapC]

theorem swapC_preimage_ne (x y : E3) :
    swapC ⁻¹' {ω : E3 → Bool | ω x ≠ ω y} = {ω | ω x ≠ ω y} := by
  ext ω
  show swapC ω x ≠ swapC ω y ↔ ω x ≠ ω y
  simp [swapC]

theorem isRadialLaw_of_preLaw {ν : Measure ℝ} {P1 : Measure (E3 → Bool)} (h1 : IsPreLaw ν P1)
    (htr : ∀ s : E3, P1.map (shift s) = P1) (hν0 : ν (Set.Iio 0) = 0) (hν1 : ν Set.univ ≤ 1) :
    IsRadialLaw ((2⁻¹ : ℝ≥0∞) • P1 + (2⁻¹ : ℝ≥0∞) • P1.map swapC) ν := by
  have := h1.isProbabilityMeasure
  have hsp : IsProbabilityMeasure (P1.map swapC) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swapC.aemeasurable).mpr inferInstance
  -- events invariant under the exchange have the same probability as under `P1`
  have hinv : ∀ A : Set (E3 → Bool), MeasurableSet A → swapC ⁻¹' A = A →
      ((2⁻¹ : ℝ≥0∞) • P1 + (2⁻¹ : ℝ≥0∞) • P1.map swapC) A = P1 A := by
    intro A hA hAs
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_swapC hA, hAs, ← add_mul, ENNReal.inv_two_add_inv_two,
      one_mul]
  have hprob : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • P1 + (2⁻¹ : ℝ≥0∞) • P1.map swapC) :=
    ⟨by rw [hinv _ MeasurableSet.univ Set.preimage_univ, measure_univ]⟩
  have hss : swapC ∘ swapC = id := by
    funext ω x
    simp [swapC]
  refine ⟨hprob, ?_, ?_, ?_, hν0, hν1, ?_⟩
  · intro x u v hu hv huv
    refine (measure_eq_zero_iff_ae_notMem (s := {ω : E3 → Bool | Mono ω x u v})).mp ?_
    rw [hinv _ (measurableSet_mono_event x u v) (swapC_preimage_mono x u v)]
    have h2 := h1.mono_null x u v hu hv huv
    rw [measureReal_def] at h2
    exact (ENNReal.toReal_eq_zero_iff _).mp h2 |>.resolve_right (measure_ne_top _ _)
  · intro t
    have e : shift t ∘ swapC = swapC ∘ shift t := rfl
    show ((2⁻¹ : ℝ≥0∞) • P1 + (2⁻¹ : ℝ≥0∞) • P1.map swapC).map (shift t) = _
    rw [Measure.map_add _ _ (measurable_shift t),
      Measure.map_smul _ (measurable_shift t).aemeasurable,
      Measure.map_smul _ (measurable_shift t).aemeasurable, htr t,
      Measure.map_map (measurable_shift t) measurable_swapC, e,
      ← Measure.map_map measurable_swapC (measurable_shift t), htr t]
  · show ((2⁻¹ : ℝ≥0∞) • P1 + (2⁻¹ : ℝ≥0∞) • P1.map swapC).map swapC = _
    rw [Measure.map_add _ _ measurable_swapC, Measure.map_smul _ measurable_swapC.aemeasurable,
      Measure.map_smul _ measurable_swapC.aemeasurable,
      Measure.map_map measurable_swapC measurable_swapC, hss, Measure.map_id, add_comm]
  · intro x y hxy
    rw [integral_spin_mul, measureReal_def,
      hinv _ (measurableSet_ne_event x y) (swapC_preimage_ne x y), ← measureReal_def,
      h1.ne_prob x y hxy]
    ring

/-- **Proposition 10, Steps 2–5.**  Laws on all finite sets of points give a stationary law. -/
theorem stationaryLaw_of_finiteLaws (h : FiniteLaws) : StationaryLaw := by
  intro hex
  obtain ⟨ν, hν0, hν1, hfin⟩ := h hex
  obtain ⟨P0, hP0⟩ := exists_preLaw hfin
  obtain ⟨P1, hP1, htr⟩ := exists_invariant_preLaw hP0
  exact ⟨_, ν, isRadialLaw_of_preLaw hP1 htr hν0 hν1⟩

end UnitSquare
