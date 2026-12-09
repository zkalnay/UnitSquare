module

public import UnitSquare.SphereL2
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Bounded measurable functions as vectors of `L²`

Auxiliary material for the proof of Theorem 12.  On a finite measure space every bounded
measurable function `f` has a class `toH μ f` in `L²(μ)`.  This file records the algebra of
these classes and the estimate

  `‖f g - f' g'‖₂ ≤ ‖f - f'‖₂ + ‖g - g'‖₂`   (`|g| ≤ 1`, `|f'| ≤ 1`),

which makes products of `L²`-continuous families of functions bounded by one continuous in
`L²` (`continuous_toH_mul`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace UnitSquare

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded measurable real function. -/
structure BM (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ ω, |f ω| ≤ C

namespace BM

variable {f g : Ω → ℝ}

theorem const (c : ℝ) : BM (fun _ : Ω => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : BM f) (hg : BM g) : BM (fun ω => f ω + g ω) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, C + D, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩

theorem neg (hf : BM f) : BM (fun ω => -f ω) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.neg, C, fun ω => by rw [abs_neg]; exact hC ω⟩

theorem sub (hf : BM f) (hg : BM g) : BM (fun ω => f ω - g ω) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : BM f) (hg : BM g) : BM (fun ω => f ω * g ω) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, C * D, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))

theorem const_mul (c : ℝ) (hf : BM f) : BM (fun ω => c * f ω) := (const c).mul hf

theorem pow (hf : BM f) (n : ℕ) : BM (fun ω => f ω ^ n) := by
  induction n with
  | zero => simpa using const (Ω := Ω) (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem finset_sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    BM (fun ω => ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Ω := Ω) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem finset_prod {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    BM (fun ω => ∏ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Ω := Ω) (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem comp (hf : BM f) {τ : Ω → Ω} (hτ : Measurable τ) : BM (fun ω => f (τ ω)) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp hτ, C, fun ω => hC (τ ω)⟩

theorem memLp (hf : BM f) (μ : Measure Ω) [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact MemLp.of_bound hf.meas.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

theorem integrable (hf : BM f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

end BM

/-- The class in `L²(μ)` of a function (zero when the function is not square integrable). -/
noncomputable def toH (μ : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 μ := by
  classical exact if h : MemLp f 2 μ then h.toLp f else 0

variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}

theorem toH_eq (hf : BM f) : toH μ f = (hf.memLp μ).toLp f := by
  simp [toH, hf.memLp μ]

theorem coeFn_toH (hf : BM f) : toH μ f =ᵐ[μ] f := by
  rw [toH_eq hf]
  exact MemLp.coeFn_toLp _

theorem toH_congr (hf : BM f) (hg : BM g) (h : f =ᵐ[μ] g) : toH μ f = toH μ g := by
  rw [toH_eq hf, toH_eq hg]
  exact (MemLp.toLp_eq_toLp_iff _ _).mpr h

theorem toH_coeFn_of_ae (hf : BM f) {v : Lp ℝ 2 μ} (h : f =ᵐ[μ] v) : toH μ f = v :=
  Lp.ext ((coeFn_toH hf).trans h)

theorem inner_toH (hf : BM f) (hg : BM g) : ⟪toH μ f, toH μ g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [toH_eq hf, toH_eq hg, inner_toLp]

theorem toH_add (hf : BM f) (hg : BM g) : toH μ (fun ω => f ω + g ω) = toH μ f + toH μ g := by
  apply Lp.ext
  filter_upwards [coeFn_toH (μ := μ) (hf.add hg), coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg,
    Lp.coeFn_add (toH μ f) (toH μ g)] with ω h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

theorem toH_sub (hf : BM f) (hg : BM g) : toH μ (fun ω => f ω - g ω) = toH μ f - toH μ g := by
  apply Lp.ext
  filter_upwards [coeFn_toH (μ := μ) (hf.sub hg), coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg,
    Lp.coeFn_sub (toH μ f) (toH μ g)] with ω h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]

theorem toH_smul (c : ℝ) (hf : BM f) : toH μ (fun ω => c * f ω) = c • toH μ f := by
  apply Lp.ext
  filter_upwards [coeFn_toH (μ := μ) (hf.const_mul c), coeFn_toH (μ := μ) hf,
    Lp.coeFn_smul c (toH μ f)] with ω h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]

theorem toH_zero : toH μ (fun _ : Ω => (0 : ℝ)) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_toH (μ := μ) (BM.const (Ω := Ω) 0), Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
  rw [h1, h2, Pi.zero_apply]

theorem toH_sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, BM (F i)) :
    toH μ (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, toH μ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using toH_zero (μ := μ)
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, BM (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [toH_add (h a (Finset.mem_insert_self a s)) (BM.finset_sum s h1), ih h1]

theorem toH_le_toH (hf : BM f) (hg : BM g) (h : ∀ ω, f ω ≤ g ω) : toH μ f ≤ toH μ g := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg] with ω h1 h2
  rw [h1, h2]
  exact h ω

theorem toH_le_toH_of_ae (hf : BM f) (hg : BM g) (h : f ≤ᵐ[μ] g) : toH μ f ≤ toH μ g := by
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg, h] with ω h1 h2 h3
  rw [h1, h2]
  exact h3

theorem ae_le_of_toH_le (hf : BM f) (hg : BM g) (h : toH μ f ≤ toH μ g) : f ≤ᵐ[μ] g := by
  rw [← Lp.coeFn_le] at h
  filter_upwards [coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg, h] with ω h1 h2 h3
  rwa [h1, h2] at h3

theorem norm_toH_le_of_abs_le (hf : BM f) (hg : BM g) (h : ∀ ω, |f ω| ≤ |g ω|) :
    ‖toH μ f‖ ≤ ‖toH μ g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_toH (μ := μ) hf, coeFn_toH (μ := μ) hg] with ω h1 h2
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h ω

/-- The basic product estimate in `L²`. -/
theorem dist_toH_mul_le {f g f' g' : Ω → ℝ} (hf : BM f) (hg : BM g) (hf' : BM f') (hg' : BM g')
    (bg : ∀ ω, |g ω| ≤ 1) (bf' : ∀ ω, |f' ω| ≤ 1) :
    dist (toH μ fun ω => f ω * g ω) (toH μ fun ω => f' ω * g' ω) ≤
      dist (toH μ f) (toH μ f') + dist (toH μ g) (toH μ g') := by
  have e : (toH μ fun ω => f ω * g ω) - (toH μ fun ω => f' ω * g' ω) =
      toH μ (fun ω => (f ω - f' ω) * g ω) + toH μ (fun ω => f' ω * (g ω - g' ω)) := by
    rw [← toH_sub (hf.mul hg) (hf'.mul hg'),
      ← toH_add ((hf.sub hf').mul hg) (hf'.mul (hg.sub hg'))]
    congr 1
    funext ω
    ring
  rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm, ← toH_sub hf hf', ← toH_sub hg hg']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_toH_le_of_abs_le ((hf.sub hf').mul hg) (hf.sub hf') fun ω => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bg ω)
  · exact norm_toH_le_of_abs_le (hf'.mul (hg.sub hg')) (hg.sub hg') fun ω => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (bf' ω)

/-- Products of `L²`-continuous families of functions bounded by one are `L²`-continuous. -/
theorem continuous_toH_mul {X : Type*} [TopologicalSpace X] {F G : X → Ω → ℝ}
    (hF : ∀ x, BM (F x)) (hG : ∀ x, BM (G x)) (bF : ∀ x ω, |F x ω| ≤ 1)
    (bG : ∀ x ω, |G x ω| ≤ 1) (cF : Continuous fun x => toH μ (F x))
    (cG : Continuous fun x => toH μ (G x)) :
    Continuous fun x => toH μ (fun ω => F x ω * G x ω) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 := tendsto_iff_dist_tendsto_zero.mp (cF.tendsto x)
  have h2 := tendsto_iff_dist_tendsto_zero.mp (cG.tendsto x)
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => dist_toH_mul_le (hF y) (hG y) (hF x) (hG x) (bG y) (bF x)) h3

omit [IsFiniteMeasure μ] in
/-- Invariance of the integral under a measure-preserving map. -/
theorem integral_comp_eq {τ : Ω → Ω} (hτ : Measurable τ) (hmap : μ.map τ = μ) (hf : BM f) :
    ∫ ω, f (τ ω) ∂μ = ∫ ω, f ω ∂μ := by
  conv_rhs => rw [← hmap]
  rw [integral_map hτ.aemeasurable hf.meas.aestronglyMeasurable]

end UnitSquare
