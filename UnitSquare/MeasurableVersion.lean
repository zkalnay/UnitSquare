module

public import UnitSquare.ParityLimit
public import UnitSquare.HaarFrameLaw
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Theorem 12, Step 7: a jointly measurable version and the Borel colouring

`ae_not_mono_sign` says that, for every fixed unit square, the signs of the continuous part
`F` at its four corners are almost surely not all equal.  To pass from "every fixed square,
almost surely" to "almost surely, almost every square" we need a version of `(ω, x) ↦ F_x(ω)`
which is measurable in both variables.

* `exists_mesh`: since `‖F_y - F_x‖² = 2 (K(0) - K(y - x))`, there are mesh sizes `η_j > 0` with
  `‖F_y - F_x‖² ≤ 2⁻ʲ` whenever `|y - x| ≤ 2 η_j`.
* `gridF P η (ω, x) = F_{p(x)}(ω)`, where `p(x)` is the corner of the cell of the grid `η ℤ³`
  containing `x`; it is jointly measurable because the grid is countable
  (`measurable_gridF`).
* `version P η = limsup_j gridF P (η j)` is jointly measurable, and for each fixed `x` it
  equals `F_x` almost surely, the mean square errors being summable (`ae_version_eq`).
* `signCol` is the colouring by the sign of the version (zero is given a fixed colour).  For
  every fixed unit square it is almost surely not monochromatic (`ae_not_mono_signCol`).
* By Tonelli's theorem (`Measure.ae_ae_comm`), for almost every sample `ω` the Borel colouring
  `x ↦ signCol (ω, x)` avoids almost every pose.  This proves `rounding_proof : Rounding`.
-/

@[expose] public section

-- Lemmas are stated in a context with `[IsProbabilityMeasure P]` and `[IsFiniteMeasure ν]`
-- (both follow from `IsRadialLaw P ν`) even when not all are used.
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### Almost sure convergence from summable mean squares -/

theorem ae_tendsto_zero_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ} (hg : ∀ j, BM (g j))
    (hb : ∀ j, ∫ ω, g j ω ^ 2 ∂μ ≤ (1 / 2 : ℝ) ^ j) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => g j ω) atTop (𝓝 0) := by
  have hmeas : ∀ j, Measurable fun ω => ENNReal.ofReal (g j ω ^ 2) := fun j =>
    ((hg j).meas.pow_const 2).ennreal_ofReal
  have hint : ∀ j, ∫⁻ ω, ENNReal.ofReal (g j ω ^ 2) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
    fun j => by
      rw [← ofReal_integral_eq_lintegral_ofReal (((hg j).pow 2).integrable μ)
        (Eventually.of_forall fun ω => sq_nonneg (g j ω))]
      exact ENNReal.ofReal_le_ofReal (hb j)
  have hsum : ∑' j, ∫⁻ ω, ENNReal.ofReal (g j ω ^ 2) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  rw [← lintegral_tsum fun j => (hmeas j).aemeasurable] at hsum
  have hm : Measurable fun ω => ∑' j, ENNReal.ofReal (g j ω ^ 2) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact .iSup fun n => Finset.measurable_sum _ fun j _ => hmeas j
  filter_upwards [ae_lt_top hm hsum] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun j => g j ω ^ 2) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have e0 : (0 : ℝ≥0∞).toReal = 0 := by simp
    rw [e0] at h
    refine h.congr fun j => ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h3.congr fun j => ?_
  simp [Real.sqrt_sq_eq_abs]

/-! ### Measurability helpers -/

theorem measurable_decide_nonneg {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun a => decide (0 ≤ f a) := by
  refine measurable_to_bool ?_
  have e : (fun a => decide (0 ≤ f a)) ⁻¹' {true} = {a | 0 ≤ f a} := by
    ext a
    simp
  rw [e]
  exact measurableSet_le measurable_const hf

theorem measurableSet_mono_joint {α Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω']
    {c : Ω' × E3 → Bool} (hc : Measurable c) {w : α → Ω'} {f g k : α → E3} (hw : Measurable w)
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    MeasurableSet {a | Mono (fun y => c (w a, y)) (f a) (g a) (k a)} := by
  have m : ∀ {r : α → E3}, Measurable r → Measurable fun a => c (w a, r a) := fun hr =>
    hc.comp (hw.prodMk hr)
  have h1 : MeasurableSet {a | c (w a, f a + g a) = c (w a, f a)} :=
    measurableSet_eq_fun (m (hf.add hg)) (m hf)
  have h2 : MeasurableSet {a | c (w a, f a + k a) = c (w a, f a)} :=
    measurableSet_eq_fun (m (hf.add hk)) (m hf)
  have h3 : MeasurableSet {a | c (w a, f a + g a + k a) = c (w a, f a)} :=
    measurableSet_eq_fun (m ((hf.add hg).add hk)) (m hf)
  exact h1.inter (h2.inter h3)

/-! ### Grids -/

/-- The grid point with integer coordinates `k` and mesh `η`. -/
noncomputable def gridPt (η : ℝ) (k : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => η * (k i : ℝ)

/-- The integer coordinates of the grid cell containing `x`. -/
noncomputable def gridIdx (η : ℝ) (x : E3) : Fin 3 → ℤ := fun i => ⌊x i / η⌋

theorem measurable_gridIdx (η : ℝ) : Measurable (gridIdx η) :=
  measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp ((continuous_coord i).measurable.div_const η)

theorem norm_gridPt_sub_le {η : ℝ} (hη : 0 < η) (x : E3) :
    ‖gridPt η (gridIdx η x) - x‖ ≤ 2 * η := by
  have hc : ∀ i, |(gridPt η (gridIdx η x) - x) i| ≤ η := by
    intro i
    have h1 := Int.floor_le (x i / η)
    have h2 := Int.lt_floor_add_one (x i / η)
    have e : (gridPt η (gridIdx η x) - x) i = η * (⌊x i / η⌋ : ℝ) - x i := rfl
    have h3 : x i = η * (x i / η) := by field_simp
    rw [e, abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hsq : ‖gridPt η (gridIdx η x) - x‖ ^ 2 ≤ (2 * η) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_E3]
    have hi := fun i => sq_le_sq' (abs_le.mp (hc i)).1 (abs_le.mp (hc i)).2
    nlinarith [hi 0, hi 1, hi 2]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

variable {P : Measure (E3 → Bool)} {ν : Measure ℝ} [IsProbabilityMeasure P] [IsFiniteMeasure ν]

/-- Mesh sizes adapted to the `L²` modulus of continuity of the continuous part. -/
theorem exists_mesh (h : IsRadialLaw P ν) :
    ∃ η : ℕ → ℝ, (∀ j, 0 < η j) ∧
      ∀ j (x y : E3), ‖y - x‖ ≤ 2 * η j → ‖FH P y - FH P x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ j := by
  have key : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : E3, ‖z‖ < δ → |kern ν z - kern ν 0| < (1 / 2 : ℝ) ^ j / 2 := by
    intro j
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp (continuous_kern ν) 0
      ((1 / 2 : ℝ) ^ j / 2) (by positivity)
    exact ⟨δ, hδ, fun z hz => by
      have := hδ' z (by rwa [dist_zero_right])
      rwa [Real.dist_eq] at this⟩
  choose δ hδ hδ' using key
  refine ⟨fun j => δ j / 4, fun j => div_pos (hδ j) (by norm_num), fun j x y hxy => ?_⟩
  have hz : ‖y - x‖ < δ j := by
    have := hδ j
    linarith
  have h1 := abs_lt.mp (hδ' j (y - x) hz)
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_FH_FH h, inner_FH_FH h, inner_FH_FH h, sub_self, sub_self]
  linarith [h1.1]

/-! ### The jointly measurable version -/

/-- The continuous part at the corner of the grid cell containing the point. -/
noncomputable def gridF (P : Measure (E3 → Bool)) (η : ℝ) (q : (E3 → Bool) × E3) : ℝ :=
  Fb P (gridPt η (gridIdx η q.2)) q.1

theorem measurable_gridF (η : ℝ) : Measurable (gridF P η) := by
  have h1 : Measurable fun q : (E3 → Bool) × (Fin 3 → ℤ) => Fb P (gridPt η q.2) q.1 :=
    measurable_from_prod_countable_left
      (f := fun q : (E3 → Bool) × (Fin 3 → ℤ) => Fb P (gridPt η q.2) q.1)
      fun k => measurable_Fb (gridPt η k)
  have h2 : Measurable fun q : (E3 → Bool) × E3 => (q.1, gridIdx η q.2) :=
    measurable_fst.prodMk ((measurable_gridIdx η).comp measurable_snd)
  exact Measurable.comp (g := fun q : (E3 → Bool) × (Fin 3 → ℤ) => Fb P (gridPt η q.2) q.1)
    (f := fun q : (E3 → Bool) × E3 => (q.1, gridIdx η q.2)) h1 h2

/-- A jointly measurable version of the continuous part. -/
noncomputable def version (P : Measure (E3 → Bool)) (η : ℕ → ℝ) (q : (E3 → Bool) × E3) : ℝ :=
  limsup (fun j => gridF P (η j) q) atTop

theorem measurable_version (η : ℕ → ℝ) : Measurable (version P η) :=
  Measurable.limsup fun j => measurable_gridF (η j)

/-- For every fixed point, the version agrees almost surely with the continuous part. -/
theorem ae_version_eq (h : IsRadialLaw P ν) {η : ℕ → ℝ} (hη : ∀ j, 0 < η j)
    (hmod : ∀ j (x y : E3), ‖y - x‖ ≤ 2 * η j → ‖FH P y - FH P x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ j)
    (x : E3) : ∀ᵐ ω ∂P, version P η (ω, x) = Fb P x ω := by
  have hg : ∀ j, BM (fun ω => Fb P (gridPt (η j) (gridIdx (η j) x)) ω - Fb P x ω) := fun j =>
    (bm_Fb _).sub (bm_Fb _)
  have hb : ∀ j, ∫ ω, (Fb P (gridPt (η j) (gridIdx (η j) x)) ω - Fb P x ω) ^ 2 ∂P ≤
      (1 / 2 : ℝ) ^ j := by
    intro j
    have e : ∫ ω, (Fb P (gridPt (η j) (gridIdx (η j) x)) ω - Fb P x ω) ^ 2 ∂P =
        ‖FH P (gridPt (η j) (gridIdx (η j) x)) - FH P x‖ ^ 2 := by
      rw [← toH_Fb h (gridPt (η j) (gridIdx (η j) x)), ← toH_Fb h x,
        ← toH_sub (bm_Fb _) (bm_Fb _), ← real_inner_self_eq_norm_sq, inner_toH (hg j) (hg j)]
      exact integral_congr_ae (Eventually.of_forall fun ω => sq _)
    rw [e]
    exact hmod j _ _ (norm_gridPt_sub_le (hη j) x)
  filter_upwards [ae_tendsto_zero_of_integral_sq_le hg hb] with ω hω
  have ht : Tendsto (fun j => gridF P (η j) (ω, x)) atTop (𝓝 (Fb P x ω)) := by
    have := hω.add_const (Fb P x ω)
    simpa [gridF] using this
  exact ht.limsup_eq

/-! ### The sign colouring -/

/-- The colouring by the sign of the measurable version; zero is given the colour `true`. -/
noncomputable def signCol (P : Measure (E3 → Bool)) (η : ℕ → ℝ) (q : (E3 → Bool) × E3) : Bool :=
  decide (0 ≤ version P η q)

theorem measurable_signCol (η : ℕ → ℝ) : Measurable (signCol P η) :=
  measurable_decide_nonneg (measurable_version η)

/-- For every fixed unit square, the sign colouring is almost surely not monochromatic. -/
theorem ae_not_mono_signCol (h : IsRadialLaw P ν) {η : ℕ → ℝ} (hη : ∀ j, 0 < η j)
    (hmod : ∀ j (x y : E3), ‖y - x‖ ≤ 2 * η j → ‖FH P y - FH P x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ j)
    {p A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : ⟪A, B⟫_ℝ = 0) :
    ∀ᵐ ω ∂P, ¬Mono (fun y => signCol P η (ω, y)) p A B := by
  filter_upwards [ae_not_mono_sign h hA hB hAB, ae_version_eq h hη hmod p,
    ae_version_eq h hη hmod (p + A), ae_version_eq h hη hmod (p + B),
    ae_version_eq h hη hmod (p + A + B)] with ω h0 e0 e1 e2 e3
  intro hm
  apply h0
  simpa only [Mono, signCol, e0, e1, e2, e3] using hm

/-! ### Theorem 12, Steps 1–7 -/

/-- **Theorem 12, Steps 1–7.**  A stationary law with radial pair correlations can be rounded
to a Borel colouring for which the monochromatic unit squares form a null set of poses. -/
theorem rounding_proof : Rounding := by
  rintro ⟨P, ν, h⟩
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt h.mass_le_one ENNReal.one_lt_top⟩
  obtain ⟨η, hη, hmod⟩ := exists_mesh h
  -- every fixed pose is almost surely not monochromatic
  have hR : ∀ t : E3 × E3 × E3, ∀ᵐ ω ∂P, Nondeg2 t.2 →
      ¬Mono (fun y => signCol P η (ω, y)) t.1 (gs2 t.2).1 (gs2 t.2).2 := by
    intro t
    by_cases hnd : Nondeg2 t.2
    · obtain ⟨h1, h2, h3⟩ := hnd.orthonormal
      filter_upwards [ae_not_mono_signCol h hη hmod (p := t.1) h1 h2 h3] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω hnd' => absurd hnd' hnd
  -- joint measurability
  have hmeas : MeasurableSet {q : (E3 × E3 × E3) × (E3 → Bool) | Nondeg2 q.1.2 →
      ¬Mono (fun y => signCol P η (q.2, y)) q.1.1 (gs2 q.1.2).1 (gs2 q.1.2).2} := by
    have h1 : MeasurableSet {q : (E3 × E3 × E3) × (E3 → Bool) | Nondeg2 q.1.2} :=
      (measurable_snd.comp measurable_fst) measurableSet_nondeg2
    have h2 : MeasurableSet {q : (E3 × E3 × E3) × (E3 → Bool) |
        Mono (fun y => signCol P η (q.2, y)) q.1.1 (gs2 q.1.2).1 (gs2 q.1.2).2} :=
      measurableSet_mono_joint (measurable_signCol η) measurable_snd
        (measurable_fst.comp measurable_fst)
        (measurable_fst.comp (measurable_gs2.comp (measurable_snd.comp measurable_fst)))
        (measurable_snd.comp (measurable_gs2.comp (measurable_snd.comp measurable_fst)))
    have e : {q : (E3 × E3 × E3) × (E3 → Bool) | Nondeg2 q.1.2 →
        ¬Mono (fun y => signCol P η (q.2, y)) q.1.1 (gs2 q.1.2).1 (gs2 q.1.2).2} =
        {q | Nondeg2 q.1.2}ᶜ ∪
          {q | Mono (fun y => signCol P η (q.2, y)) q.1.1 (gs2 q.1.2).1 (gs2 q.1.2).2}ᶜ := by
      ext q
      simp only [Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    rw [e]
    exact h1.compl.union h2.compl
  -- Tonelli
  have hswap := (Measure.ae_ae_comm (μ := (volume : Measure (E3 × E3 × E3))) (ν := P)
    (p := fun t ω => Nondeg2 t.2 →
      ¬Mono (fun y => signCol P η (ω, y)) t.1 (gs2 t.2).1 (gs2 t.2).2) hmeas).mp
    (Eventually.of_forall hR)
  have hnd : ∀ᵐ t ∂(volume : Measure (E3 × E3 × E3)), Nondeg2 t.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae ae_nondeg2
  obtain ⟨ω, hω⟩ := hswap.exists
  refine ⟨fun y => signCol P η (ω, y), (measurable_signCol η).comp measurable_prodMk_left, ?_⟩
  filter_upwards [hω, hnd] with t ht hndt u v hgs
  obtain ⟨hu, hv⟩ := hgs.unique hndt.isGramSchmidt
  rw [hu, hv]
  exact ht hndt

end UnitSquare
