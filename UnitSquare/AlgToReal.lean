module

public import UnitSquare.FiniteLaws
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Proposition 10, Step 1: from algebraic points to real points

Proposition 8 of the paper provides laws on finite sets of *real algebraic* points
(`AlgLaws`).  Step 1 of the proof of Proposition 10 transports them to arbitrary finite sets
of real points: by the transfer principle for real closed fields, a finite configuration of
real points has realizations by algebraic points, arbitrarily close to it, in which every unit
square of the configuration is still a unit square.  This consequence of the transfer
principle is the proposition `AlgebraicRealization`.  It is proved in `Realization.lean`
(`algebraicRealization_proof`), by an elementary argument instead of the transfer principle.

`finiteLaws_of_algLaws : AlgLaws → AlgebraicRealization → FiniteLaws` is proved: the laws on
the realizations within `1 / (n + 1)` are pulled back to the given points and mixed along an
ultrafilter; the pair correlations converge because the kernel is continuous.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-- A point of `ℝ³` with real algebraic coordinates. -/
def IsAlgPt (x : E3) : Prop := ∀ i, IsAlgebraic ℚ (x i)

/-- **Proposition 8** as a proposition: an avoiding colouring yields a spectral measure `ν`
such that every finite set `J` of real algebraic points carries a law of colourings avoiding
the unit squares of `J` with pair correlations `∫ sinc(t|x - y|) dν(t)`.  (In the paper: the
vector of these correlations lies in the polytope `P(J)`.) -/
def AlgLaws : Prop :=
  (∃ c : E3 → Bool, Avoids c) → ∃ ν : Measure ℝ, ν (Set.Iio 0) = 0 ∧ ν Set.univ ≤ 1 ∧
    ∀ J : Finset E3, (∀ x ∈ J, IsAlgPt x) → ∃ P : Measure (E3 → Bool), IsLawOn ν J P

/-- **Algebraic realizations** (a consequence of the transfer principle for real closed
fields, used in Lemma 6 and in Step 1 of Proposition 10): every finite set `J` of points of
`ℝ³` has, for every `ε > 0`, a realization `φ` by real algebraic points within `ε` of the
original points, such that every unit square with vertices in `J` is mapped to a unit square.

The statement "there are points `y_x` (`x ∈ J`) in prescribed rational boxes satisfying the
unit-square equations of Lemma 5 for the squares of `J`" is an existential sentence over `ℚ`
in the language of ordered fields; it holds in `ℝ`, hence in the real closed field of real
algebraic numbers.  Proved as `algebraicRealization_proof` in `Realization.lean`. -/
def AlgebraicRealization : Prop :=
  ∀ (J : Finset E3) (ε : ℝ), 0 < ε → ∃ φ : E3 → E3,
    (∀ x ∈ J, IsAlgPt (φ x)) ∧ (∀ x ∈ J, ‖φ x - x‖ < ε) ∧
    ∀ x u v : E3, x ∈ J → x + u ∈ J → x + v ∈ J → x + u + v ∈ J →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      ‖φ (x + u) - φ x‖ = 1 ∧ ‖φ (x + v) - φ x‖ = 1 ∧
        ⟪φ (x + u) - φ x, φ (x + v) - φ x⟫_ℝ = 0 ∧
        φ (x + u + v) = φ x + (φ (x + u) - φ x) + (φ (x + v) - φ x)

/-- Precomposition of a colouring with a map of points. -/
def pullC (φ : E3 → E3) (ω : E3 → Bool) : E3 → Bool := fun x => ω (φ x)

theorem measurable_pullC (φ : E3 → E3) : Measurable (pullC φ) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (φ x)

/-- **Proposition 10, Step 1.**  Laws on finite sets of algebraic points give laws on finite
sets of real points, given algebraic realizations. -/
theorem finiteLaws_of_algLaws (hA : AlgLaws) (hR : AlgebraicRealization) : FiniteLaws := by
  classical
  intro hex
  obtain ⟨ν, hν0, hν1, halg⟩ := hA hex
  have hνfin : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν1 ENNReal.one_lt_top⟩
  refine ⟨ν, hν0, hν1, fun J => ?_⟩
  choose φ hφalg hφclose hφsq using fun n : ℕ => hR J (1 / ((n : ℝ) + 1)) (by positivity)
  have hJn : ∀ n, ∀ y ∈ J.image (φ n), IsAlgPt y := fun n y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hφalg n x hx
  choose Pn hPn using fun n => halg (J.image (φ n)) (hJn n)
  have hprobn : ∀ n, IsProbabilityMeasure (Pn n) := fun n => (hPn n).isProbabilityMeasure
  have hprob' : ∀ n, IsProbabilityMeasure ((Pn n).map (pullC (φ n))) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pullC _).aemeasurable).mpr inferInstance
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨P, hP, hmix⟩ := exists_mixture_finite (isMean_umean 𝒰)
    (fun n => (Pn n).map (pullC (φ n)))
  have hconv : ∀ x ∈ J, Tendsto (fun n => φ n x) atTop (𝓝 x) := fun x hx =>
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hφclose n x hx).le) (tendsto_const_div_nat 1))
  refine ⟨P, ⟨hP, ?_, ?_⟩⟩
  · -- avoidance
    intro x u v hx hxu hxv hxuv hu hv huv
    refine (measure_eq_zero_iff_ae_notMem (s := {ω : E3 → Bool | Mono ω x u v})).mp ?_
    have h0 : P.real {ω | Mono ω x u v} = 0 := by
      rw [hmix _ (Set.toFinite _) _ (dependsOn_mono x u v)]
      have e : (fun n => ((Pn n).map (pullC (φ n))).real {ω | Mono ω x u v}) = fun _ => 0 := by
        funext n
        obtain ⟨h1, h2, h3, h4⟩ := hφsq n x u v hx hxu hxv hxuv hu hv huv
        rw [map_measureReal_apply (measurable_pullC _) (measurableSet_mono_event x u v)]
        have hpre : pullC (φ n) ⁻¹' {ω | Mono ω x u v} =
            {ω | Mono ω (φ n x) (φ n (x + u) - φ n x) (φ n (x + v) - φ n x)} := by
          ext ω
          show (ω (φ n (x + u)) = ω (φ n x) ∧ ω (φ n (x + v)) = ω (φ n x) ∧
              ω (φ n (x + u + v)) = ω (φ n x)) ↔
            (ω (φ n x + (φ n (x + u) - φ n x)) = ω (φ n x) ∧
              ω (φ n x + (φ n (x + v) - φ n x)) = ω (φ n x) ∧
              ω (φ n x + (φ n (x + u) - φ n x) + (φ n (x + v) - φ n x)) = ω (φ n x))
          rw [← h4, add_sub_cancel, add_sub_cancel]
        rw [hpre]
        refine measureReal_eq_zero_of_ae ((hPn n).avoids _ _ _ (mem_image_of_mem _ hx) ?_ ?_ ?_
          h1 h2 h3)
        · rw [add_sub_cancel]
          exact mem_image_of_mem _ hxu
        · rw [add_sub_cancel]
          exact mem_image_of_mem _ hxv
        · rw [← h4]
          exact mem_image_of_mem _ hxuv
      rw [e]
      exact (isMean_umean 𝒰).zero
    rw [measureReal_def] at h0
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  · -- pair correlations
    intro x hx y hy hxy
    rw [integral_spin_mul, hmix _ (Set.toFinite _) _ (dependsOn_ne x y)]
    have hlim : Tendsto (fun n => ((Pn n).map (pullC (φ n))).real {ω | ω x ≠ ω y}) atTop
        (𝓝 ((1 - ∫ t, Real.sinc (t * dist x y) ∂ν) / 2)) := by
      have hd : Tendsto (fun n => φ n x - φ n y) atTop (𝓝 (x - y)) :=
        (hconv x hx).sub (hconv y hy)
      have hk : Tendsto (fun n => (1 - kern ν (φ n x - φ n y)) / 2) atTop
          (𝓝 ((1 - kern ν (x - y)) / 2)) :=
        (tendsto_const_nhds.sub (((continuous_kern ν).tendsto _).comp hd)).div_const 2
      have hk' : (1 - kern ν (x - y)) / 2 = (1 - ∫ t, Real.sinc (t * dist x y) ∂ν) / 2 := by
        rw [kern, dist_eq_norm]
      rw [← hk']
      refine hk.congr' ?_
      have hne : ∀ᶠ n in atTop, φ n x - φ n y ≠ 0 := hd.eventually_ne (sub_ne_zero.mpr hxy)
      filter_upwards [hne] with n hn
      have hne' : φ n x ≠ φ n y := sub_ne_zero.mp hn
      rw [map_measureReal_apply (measurable_pullC _) (measurableSet_ne_event x y)]
      have h1 := integral_spin_mul (Pn n) (φ n x) (φ n y)
      rw [(hPn n).corr _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) hne'] at h1
      show (1 - kern ν (φ n x - φ n y)) / 2 = (Pn n).real {ω | ω (φ n x) ≠ ω (φ n y)}
      rw [kern, ← dist_eq_norm]
      linarith
    rw [umean_eq_of_tendsto (hlim.mono_left (Ultrafilter.of_le atTop))]
    ring

/-- **Proposition 10** from Proposition 8 and algebraic realizations. -/
theorem stationaryLaw_of_algLaws (hA : AlgLaws) (hR : AlgebraicRealization) : StationaryLaw :=
  stationaryLaw_of_finiteLaws (finiteLaws_of_algLaws hA hR)

end UnitSquare
