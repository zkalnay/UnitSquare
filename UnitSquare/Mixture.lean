module

public import UnitSquare.Means
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Mixtures of random colourings

Let `(μ i)` be a family of probability measures on the colourings `ι → Bool` (with the product
σ-algebra) and `Λ` a mean on the index set.  Then there is a probability measure `P` with

  `P(A) = Λ (i ↦ μ i (A))`   for every event `A` depending on finitely many coordinates

(`exists_mixture`).  The finite-dimensional marginals `Λ (i ↦ μ i (·))` are consistent because
`Λ` is finitely additive, and `P` is their projective limit, which exists by the Kolmogorov
extension theorem (`MeasureTheory.projectiveLimit`).

A probability measure on `ι → Bool` is determined by the probabilities of the events depending
on finitely many coordinates (`measure_ext_of_finite_dim`).

This replaces Steps 2, 4 and 5 of the proof of Proposition 10 (the consistent family and the
Riesz–Markov representation on the compact product).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace UnitSquare

variable {ι : Type*}

/-! ### Events depending on finitely many coordinates -/

open Classical in
/-- Extension of a pattern on `W` by `false`. -/
noncomputable def extFalse (W : Finset ι) (b : W → Bool) : ι → Bool :=
  fun x => if h : x ∈ W then b ⟨x, h⟩ else false

theorem restrict_extFalse (W : Finset ι) (b : W → Bool) : W.restrict (extFalse W b) = b := by
  funext x
  simp [extFalse, Finset.restrict]

/-- An event depending only on the coordinates in `W` is a cylinder over `W`. -/
theorem eq_preimage_of_dependsOn {W : Finset ι} {A : Set (ι → Bool)}
    (hA : DependsOn (fun ω => ω ∈ A) (W : Set ι)) :
    A = W.restrict ⁻¹' {b | extFalse W b ∈ A} := by
  ext ω
  have h := hA (x := ω) (y := extFalse W (W.restrict ω)) (fun i hi => by
    simp [extFalse, Finset.restrict, Finset.mem_coe.mp hi])
  show ω ∈ A ↔ extFalse W (W.restrict ω) ∈ A
  exact Iff.of_eq h

theorem measurableSet_of_dependsOn {W : Finset ι} {A : Set (ι → Bool)}
    (hA : DependsOn (fun ω => ω ∈ A) (W : Set ι)) : MeasurableSet A := by
  rw [eq_preimage_of_dependsOn hA]
  exact (Finset.measurable_restrict W) (MeasurableSet.of_discrete)

theorem measurableSet_of_dependsOn_finite {s : Set ι} (hs : s.Finite) {A : Set (ι → Bool)}
    (hA : DependsOn (fun ω => ω ∈ A) s) : MeasurableSet A :=
  measurableSet_of_dependsOn (W := hs.toFinset) (by rwa [hs.coe_toFinset])

theorem dependsOn_restrict_preimage (W : Finset ι) (S : Set (W → Bool)) :
    DependsOn (fun ω : ι → Bool => ω ∈ W.restrict ⁻¹' S) (W : Set ι) := by
  intro ω ω' h
  have e : W.restrict ω = W.restrict ω' := by
    funext x
    exact h x x.2
  show (W.restrict ω ∈ S) = (W.restrict ω' ∈ S)
  rw [e]

open Classical in
/-- A finite measure on a finite discrete space is the sum of its values on points. -/
theorem measureReal_eq_sum_ite {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) [IsFiniteMeasure m] (S : Set α) :
    m.real S = ∑ b, if b ∈ S then m.real {b} else 0 := by
  rw [← Finset.sum_filter, sum_measureReal_singleton]
  congr 1
  ext b
  simp

/-- A finite measure on colourings is determined by its finite-dimensional marginals. -/
theorem measure_ext_of_finite_dim {P P' : Measure (ι → Bool)} [IsFiniteMeasure P]
    [IsFiniteMeasure P']
    (h : ∀ (W : Finset ι) (S : Set (W → Bool)), P (W.restrict ⁻¹' S) = P' (W.restrict ⁻¹' S)) :
    P = P' := by
  have h1 : IsProjectiveLimit P (fun W : Finset ι => P.map W.restrict) := fun W => rfl
  have h2 : IsProjectiveLimit P' (fun W : Finset ι => P.map W.restrict) := fun W => by
    ext S hS
    rw [Measure.map_apply (Finset.measurable_restrict W) hS,
      Measure.map_apply (Finset.measurable_restrict W) hS, h]
  have : ∀ W : Finset ι, IsFiniteMeasure ((fun W : Finset ι => P.map W.restrict) W) := fun W => by
    dsimp only
    infer_instance
  exact h1.unique h2

/-! ### The mixture -/

/-- **Mixtures.**  A mean of probability measures on colourings is a probability measure, as
far as events depending on finitely many coordinates are concerned. -/
theorem exists_mixture {I : Type*} {Λ : (I → ℝ) → ℝ} (hΛ : IsMean Λ)
    (μ : I → Measure (ι → Bool)) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ P : Measure (ι → Bool), IsProbabilityMeasure P ∧
      ∀ (W : Finset ι) (A : Set (ι → Bool)), DependsOn (fun ω => ω ∈ A) (W : Set ι) →
        P.real A = Λ (fun i => (μ i).real A) := by
  classical
  -- the marginals
  have hmp : ∀ (i : I) (W : Finset ι), IsProbabilityMeasure ((μ i).map W.restrict) := fun i W =>
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict W).aemeasurable).mpr
      inferInstance
  have hmr : ∀ (i : I) (W : Finset ι) (S : Set (W → Bool)),
      ((μ i).map W.restrict).real S = (μ i).real (W.restrict ⁻¹' S) := fun i W S =>
    map_measureReal_apply (Finset.measurable_restrict W) MeasurableSet.of_discrete
  -- the weights of the mixture
  set q : (W : Finset ι) → (W → Bool) → ℝ :=
    fun W b => Λ (fun i => (μ i).real (W.restrict ⁻¹' {b})) with hq
  have hbd : ∀ (A : Set (ι → Bool)), BddFun (fun i => (μ i).real A) := fun A =>
    BddFun.of_measureReal μ A
  have q_nonneg : ∀ W b, 0 ≤ q W b := fun W b => hΛ.nonneg _ (hbd _) fun i => measureReal_nonneg
  -- finite additivity
  have q_sum : ∀ (W : Finset ι) (S : Set (W → Bool)),
      Λ (fun i => (μ i).real (W.restrict ⁻¹' S)) = ∑ b, if b ∈ S then q W b else 0 := by
    intro W S
    have e : (fun i => (μ i).real (W.restrict ⁻¹' S)) =
        fun i => ∑ b : W → Bool, if b ∈ S then (μ i).real (W.restrict ⁻¹' {b}) else 0 := by
      funext i
      have := hmp i W
      rw [← hmr i W S, measureReal_eq_sum_ite]
      exact Finset.sum_congr rfl fun b _ => by rw [hmr i W {b}]
    rw [e, hΛ.sum _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ S
      · simp only [hb, ↓reduceIte, hq]
      · simp only [hb, ↓reduceIte]
        exact hΛ.zero
    · by_cases hb : b ∈ S
      · simp only [hb, ↓reduceIte]
        exact hbd _
      · simp only [hb, ↓reduceIte]
        exact BddFun.const 0
  have q_one : ∀ W : Finset ι, ∑ b, q W b = 1 := by
    intro W
    have h1 := q_sum W Set.univ
    simp only [Set.preimage_univ, Set.mem_univ, ↓reduceIte] at h1
    rw [← h1]
    have e : (fun i => (μ i).real Set.univ) = fun _ => (1 : ℝ) := by
      funext i
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [e, hΛ.one]
  -- the finite-dimensional laws
  have hpmf : ∀ W : Finset ι, ∑ b, ENNReal.ofReal (q W b) = 1 := fun W => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => q_nonneg W b, q_one, ENNReal.ofReal_one]
  set Q : (W : Finset ι) → Measure (W → Bool) :=
    fun W => (PMF.ofFintype (fun b => ENNReal.ofReal (q W b)) (hpmf W)).toMeasure with hQ
  have hQs : ∀ (W : Finset ι) (b : W → Bool), Q W {b} = ENNReal.ofReal (q W b) := fun W b => by
    rw [hQ, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton b), PMF.ofFintype_apply]
  have hQp : ∀ W, IsProbabilityMeasure (Q W) := fun W => by
    rw [hQ]
    infer_instance
  have hQr : ∀ (W : Finset ι) (S : Set (W → Bool)),
      (Q W).real S = Λ (fun i => (μ i).real (W.restrict ⁻¹' S)) := by
    intro W S
    rw [q_sum, measureReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [measureReal_def, hQs, ENNReal.toReal_ofReal (q_nonneg W b)]
  -- consistency
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ι => Bool) Q := by
    intro W W' hWW'
    refine Measure.ext_of_singleton fun b' => ?_
    set r : (W → Bool) → (W' → Bool) := Finset.restrict₂ (π := fun _ : ι => Bool) hWW' with hr
    have hm : Measurable r := Finset.measurable_restrict₂ hWW'
    have hfin : IsFiniteMeasure ((Q W).map r) := by
      have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (hQp W)
      infer_instance
    have hreal : (Q W').real {b'} = ((Q W).map r).real {b'} := by
      rw [map_measureReal_apply hm (MeasurableSet.singleton b'), hQr, hQr]
      rfl
    rw [measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hfinQ : ∀ W, IsFiniteMeasure (Q W) := fun W => inferInstance
  have hlim := isProjectiveLimit_projectiveLimit (α := fun _ : ι => Bool) hproj
  refine ⟨projectiveLimit (α := fun _ : ι => Bool) Q hproj, ?_, ?_⟩
  · constructor
    have h1 := hlim ∅
    have h2 : (projectiveLimit (α := fun _ : ι => Bool) Q hproj) Set.univ =
        ((projectiveLimit (α := fun _ : ι => Bool) Q hproj).map
          (∅ : Finset ι).restrict) Set.univ := by
      rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, Set.preimage_univ]
    rw [h2, h1, measure_univ]
  · intro W A hA
    have hAeq := eq_preimage_of_dependsOn hA
    have h1 := hlim W
    set S : Set (W → Bool) := {b | extFalse W b ∈ A} with hS
    have h2 : (projectiveLimit (α := fun _ : ι => Bool) Q hproj).real (W.restrict ⁻¹' S) =
        (Q W).real S := by
      rw [← h1, map_measureReal_apply (Finset.measurable_restrict W) MeasurableSet.of_discrete]
    have h3 : (fun i => (μ i).real A) = fun i => (μ i).real (W.restrict ⁻¹' S) := by
      rw [← hAeq]
    rw [h3, ← hQr, ← h2, ← hAeq]

/-- `exists_mixture` for events depending on a finite set of coordinates. -/
theorem exists_mixture_finite {I : Type*} {Λ : (I → ℝ) → ℝ} (hΛ : IsMean Λ)
    (μ : I → Measure (ι → Bool)) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ P : Measure (ι → Bool), IsProbabilityMeasure P ∧
      ∀ (s : Set ι), s.Finite → ∀ A : Set (ι → Bool), DependsOn (fun ω => ω ∈ A) s →
        P.real A = Λ (fun i => (μ i).real A) := by
  obtain ⟨P, hP, hmix⟩ := exists_mixture hΛ μ
  exact ⟨P, hP, fun s hs A hA => hmix hs.toFinset A (by rwa [hs.coe_toFinset])⟩

end UnitSquare
