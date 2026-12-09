module

public import UnitSquare.Archimedes
public import UnitSquare.HaarFrameLaw
public import UnitSquare.SphereConv
public import UnitSquare.Realization
public import UnitSquare.WeakLimit

/-!
# Averaging plane waves over all rotations

The last step of the proof of the rotation-averaging theorem (Theorem 19 of Hoff, Hu and Liu,
Lemma 7 of the paper).  Let `Λ` be a measure on `ℝ³` of mass at most `1`, and suppose that

`∑_l β_l ∫ cos⟨ξ, R z_l⟩ dΛ(ξ) ≤ M`

for every rotation `R` whose matrix has algebraic entries and for which no `R z_l` has a
vanishing first or second coordinate.  Then `∑_l β_l ∫ sinc(t |z_l|) dν(t) ≤ M` for a
probability measure `ν` on `[0, ∞]`, namely the law of `|ξ|` with the missing mass at `∞`.

* The inequality extends to all real rotations `R` with the same nonvanishing conditions:
  rotations with algebraic entries are dense (`mem_closure_algFrames`, from
  `exists_algebraic_approx`), and the left side is continuous in `R`.
* Almost every rotation satisfies the nonvanishing conditions, so the inequality can be
  integrated against the Haar measure; by Archimedes' theorem the average of `cos⟨ξ, R z⟩` over
  `R` is `sinc(|ξ| |z|)` (`integral_cos_inner_frameVec`).

A rotation is represented by its frame `p = (R e₁, R e₂, R e₃)`, and `R z` is
`frameVec p (coords z)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### The spherical average of a plane wave -/

theorem integral_cos_mul_Icc (c : ℝ) :
    ∫ t, Real.cos (c * t) ∂((2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      Real.sinc c := by
  rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h2 : ((2⁻¹ : ℝ≥0∞)).toReal = 2⁻¹ := by
    rw [ENNReal.toReal_inv]
    norm_num
  rw [h2]
  by_cases hc : c = 0
  · subst hc
    simp
    norm_num
  · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos,
      Real.sinc_of_ne_zero hc, mul_one, mul_neg, Real.sin_neg]
    simp only [smul_eq_mul]
    field_simp
    ring

variable {ρ : Measure (E3 × E3 × E3)}

theorem dot_coords_self (x : E3) : dot (coords x) (coords x) = ‖x‖ ^ 2 := by
  rw [← inner_eq_dot_coords, real_inner_self_eq_norm_sq]

theorem dot_unit_coords {x : E3} (hx : x ≠ 0) :
    dot (‖x‖⁻¹ • coords x) (‖x‖⁻¹ • coords x) = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [dot_smul_left, dot_smul_right, dot_coords_self]
  field_simp

theorem frameVec_coords_eq {z : E3} (hz : z ≠ 0) (p : E3 × E3 × E3) :
    frameVec p (coords z) = ‖z‖ • frameVec p (‖z‖⁻¹ • coords z) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [← frameVec_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- **The average of a plane wave over all rotations.** -/
theorem integral_cos_inner_frameVec (hρ : IsHaarFrame ρ) (ξ z : E3) :
    ∫ p, Real.cos ⟪ξ, frameVec p (coords z)⟫_ℝ ∂ρ = Real.sinc (‖ξ‖ * ‖z‖) := by
  have := hρ.isProbabilityMeasure
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  by_cases hz : z = 0
  · subst hz
    have h0 : ∀ p : E3 × E3 × E3, frameVec p (coords (0 : E3)) = 0 := by
      intro p
      simp [frameVec, fromCoord, coords]
    simp [h0]
  have ha := dot_unit_coords hξ
  have hb := dot_unit_coords hz
  have key : ∀ p : E3 × E3 × E3, ⟪ξ, frameVec p (coords z)⟫_ℝ =
      (‖ξ‖ * ‖z‖) * dot (‖ξ‖⁻¹ • coords ξ) (coords (frameVec p (‖z‖⁻¹ • coords z))) := by
    intro p
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    rw [frameVec_coords_eq hz, inner_smul_right, inner_eq_dot_coords, dot_smul_left]
    field_simp
  simp only [key]
  have hmeas : Measurable fun q : E3 × E3 × E3 =>
      dot (‖ξ‖⁻¹ • coords ξ) (coords (frameVec q (‖z‖⁻¹ • coords z))) := by
    have hc : Continuous fun q : E3 × E3 × E3 =>
        dot (‖ξ‖⁻¹ • coords ξ) (coords (frameVec q (‖z‖⁻¹ • coords z))) := by
      have h1 := continuous_coords.comp (continuous_frameVec (‖z‖⁻¹ • coords z))
      have h2 : ∀ i, Continuous fun q : E3 × E3 × E3 =>
          coords (frameVec q (‖z‖⁻¹ • coords z)) i := fun i => (continuous_apply i).comp h1
      unfold dot
      exact ((continuous_const.mul (h2 0)).add (continuous_const.mul (h2 1))).add
        (continuous_const.mul (h2 2))
    exact hc.measurable
  have hcm : AEStronglyMeasurable (fun t : ℝ => Real.cos (‖ξ‖ * ‖z‖ * t))
      (ρ.map fun q : E3 × E3 × E3 =>
        dot (‖ξ‖⁻¹ • coords ξ) (coords (frameVec q (‖z‖⁻¹ • coords z)))) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [← integral_cos_mul_Icc (‖ξ‖ * ‖z‖), ← hρ.map_dot_frameVec_eq ha hb,
    integral_map (f := fun t : ℝ => Real.cos (‖ξ‖ * ‖z‖ * t)) hmeas.aemeasurable hcm]

/-- A coordinate of the image of a nonzero vector under a Haar-random rotation almost surely
does not vanish. -/
theorem IsHaarFrame.measure_coord_eq_zero (hρ : IsHaarFrame ρ) {z : E3} (hz : z ≠ 0)
    (i : Fin 3) : ρ {p | frameVec p (coords z) i = 0} = 0 := by
  have hb := dot_unit_coords hz
  have ha : dot (Pi.single i 1 : Coord) (Pi.single i 1 : Coord) = 1 := by
    fin_cases i <;> simp [dot]
  have hdot : ∀ w : E3, dot (Pi.single i 1 : Coord) (coords w) = w i := by
    intro w
    fin_cases i <;> simp [dot]
  have hmeas : Measurable fun q : E3 × E3 × E3 =>
      dot (Pi.single i 1 : Coord) (coords (frameVec q (‖z‖⁻¹ • coords z))) := by
    simp only [hdot]
    exact ((continuous_coord i).comp (continuous_frameVec _)).measurable
  have hset : {p : E3 × E3 × E3 | frameVec p (coords z) i = 0} =
      (fun q : E3 × E3 × E3 =>
        dot (Pi.single i 1 : Coord) (coords (frameVec q (‖z‖⁻¹ • coords z)))) ⁻¹' {0} := by
    ext p
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hdot]
    rw [frameVec_coords_eq hz p]
    change ‖z‖ * frameVec p (‖z‖⁻¹ • coords z) i = 0 ↔ _
    rw [mul_eq_zero]
    exact ⟨fun h => h.resolve_left hn, fun h => Or.inr h⟩
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton 0),
    hρ.map_dot_frameVec_eq ha hb, smul_apply,
    Measure.restrict_apply (measurableSet_singleton 0)]
  simp

/-! ### Rotations with algebraic entries are dense -/

/-- Frames with algebraic coordinates are dense among the frames. -/
theorem mem_closure_algFrames {p : E3 × E3 × E3} (hp : IsFrame p.1 p.2.1 p.2.2) :
    p ∈ closure {q : E3 × E3 × E3 | IsFrame q.1 q.2.1 q.2.2 ∧
      IsAlgPt q.1 ∧ IsAlgPt q.2.1 ∧ IsAlgPt q.2.2} := by
  classical
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty ((Fin 3 × Fin 3) ≃ Fin N) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  -- the three vectors of the frame
  obtain ⟨vec, hv0, hv1, hv2⟩ :
      ∃ vec : Fin 3 → E3, vec 0 = p.1 ∧ vec 1 = p.2.1 ∧ vec 2 = p.2.2 :=
    ⟨![p.1, p.2.1, p.2.2], rfl, rfl, rfl⟩
  have hδ : ∀ i j : Fin 3, ⟪vec i, vec j⟫_ℝ = if i = j then 1 else 0 := by
    have hA : ⟪p.1, p.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hp.normA]
      norm_num
    have hB : ⟪p.2.1, p.2.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hp.normB]
      norm_num
    have hn : ⟪p.2.2, p.2.2⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hp.normN]
      norm_num
    have hBA : ⟪p.2.1, p.1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hp.AB
    have hnA : ⟪p.2.2, p.1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hp.An
    have hnB : ⟪p.2.2, p.2.1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hp.Bn
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hv0, hv1, hv2, hp.normA, hp.normB, hp.normN, hp.AB, hp.An, hp.Bn, hBA, hnA, hnB]
  obtain ⟨x, hx⟩ : ∃ x : Fin N → ℝ, ∀ i k, x (e (i, k)) = vec i k :=
    ⟨fun n => vec (e.symm n).1 (e.symm n).2, fun i k => by simp⟩
  obtain ⟨x', hx'alg, hx'ε, hrel⟩ := exists_algebraic_approx N x (ε / 2) (half_pos hε)
  obtain ⟨vec', hvec'⟩ : ∃ vec' : Fin 3 → E3, ∀ i k, vec' i k = x' (e (i, k)) :=
    ⟨fun i => WithLp.toLp 2 fun k => x' (e (i, k)), fun i k => rfl⟩
  -- the orthonormality relations are rational relations between the coordinates
  have hδ' : ∀ i j : Fin 3, ⟪vec' i, vec' j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    have h2 : (algebraMap ℚ ℝ) (if i = j then 1 else 0) = if i = j then (1 : ℝ) else 0 := by
      split_ifs <;> simp
    have h := hrel
      (MvPolynomial.X (e (i, 0)) * MvPolynomial.X (e (j, 0)) +
        MvPolynomial.X (e (i, 1)) * MvPolynomial.X (e (j, 1)) +
        MvPolynomial.X (e (i, 2)) * MvPolynomial.X (e (j, 2)) -
        MvPolynomial.C (if i = j then 1 else 0)) (by
          simp only [map_sub, map_add, map_mul, evq_X, evq_C, hx]
          have h1 := hδ i j
          rw [inner_E3] at h1
          rw [h1, h2, sub_self])
    simp only [map_sub, map_add, map_mul, evq_X, evq_C, ← hvec'] at h
    rw [inner_E3]
    rw [h2] at h
    linarith
  have hnorm : ∀ i, ‖vec' i‖ = 1 := by
    intro i
    have h := hδ' i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hclose : ∀ i, dist (vec i) (vec' i) < ε := by
    intro i
    rw [dist_eq_norm]
    have hi : ∀ k : Fin 3, ((vec i - vec' i) k) ^ 2 < (ε / 2) ^ 2 := by
      intro k
      have h := hx'ε (e (i, k))
      rw [hx i k, ← hvec' i k, abs_sub_comm] at h
      exact sq_lt_sq' (abs_lt.mp h).1 (abs_lt.mp h).2
    have hsq : ‖vec i - vec' i‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_E3]
      nlinarith [hi 0, hi 1, hi 2, sq_nonneg ε]
    exact (abs_lt_of_sq_lt_sq' hsq hε.le).2
  refine ⟨(vec' 0, vec' 1, vec' 2), ⟨⟨hnorm 0, hnorm 1, hnorm 2, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · simpa using hδ' 0 1
  · simpa using hδ' 0 2
  · simpa using hδ' 1 2
  · intro k
    rw [hvec']
    exact hx'alg _
  · intro k
    rw [hvec']
    exact hx'alg _
  · intro k
    rw [hvec']
    exact hx'alg _
  · rw [Prod.dist_eq, Prod.dist_eq]
    simp only [max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hv0]
      exact hclose 0
    · rw [← hv1]
      exact hclose 1
    · rw [← hv2]
      exact hclose 2

/-! ### The average over all rotations -/

theorem continuous_integral_cos_inner (Λ : Measure E3) [IsFiniteMeasure Λ] (z : E3) :
    Continuous fun p : E3 × E3 × E3 => ∫ ξ, Real.cos ⟪ξ, frameVec p (coords z)⟫_ℝ ∂Λ := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun p => ?_) (fun p => ?_)
    (integrable_const 1) ?_
  · exact (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  · exact Eventually.of_forall fun ξ =>
      Real.continuous_cos.comp (continuous_const.inner (continuous_frameVec (coords z)))

/-- **The last step of the rotation-averaging theorem.** -/
theorem exists_spectral_of_algFrames {Λ : Measure E3} [IsFiniteMeasure Λ] (hΛ1 : Λ Set.univ ≤ 1)
    {N : ℕ} (z : Fin N → E3) (hz : ∀ l, z l ≠ 0) (β : Fin N → ℝ) (M : ℝ)
    (hQ : ∀ p : E3 × E3 × E3, IsFrame p.1 p.2.1 p.2.2 →
      IsAlgPt p.1 → IsAlgPt p.2.1 → IsAlgPt p.2.2 →
      (∀ l, frameVec p (coords (z l)) 0 ≠ 0 ∧ frameVec p (coords (z l)) 1 ≠ 0) →
      ∑ l, β l * ∫ ξ, Real.cos ⟪ξ, frameVec p (coords (z l))⟫_ℝ ∂Λ ≤ M) :
    ∃ ν : Measure ℝ≥0∞, IsProbabilityMeasure ν ∧ ∑ l, β l * ∫ t, sincTop ‖z l‖ t ∂ν ≤ M := by
  have hρ := isHaarFrame_haarFrame
  have hprob := hρ.isProbabilityMeasure
  obtain ⟨Q, hQdef⟩ : ∃ Q : E3 × E3 × E3 → ℝ, Q = fun p =>
      ∑ l, β l * ∫ ξ, Real.cos ⟪ξ, frameVec p (coords (z l))⟫_ℝ ∂Λ := ⟨_, rfl⟩
  have hQc : Continuous Q := by
    rw [hQdef]
    exact continuous_finsetSum _ fun l _ =>
      continuous_const.mul (continuous_integral_cos_inner Λ (z l))
  -- the inequality for all real frames with the nonvanishing conditions
  have hreal : ∀ p : E3 × E3 × E3, IsFrame p.1 p.2.1 p.2.2 →
      (∀ l, frameVec p (coords (z l)) 0 ≠ 0 ∧ frameVec p (coords (z l)) 1 ≠ 0) → Q p ≤ M := by
    intro p hp hadm
    by_contra hlt
    have hlt' : M < Q p := not_le.mp hlt
    have hopen : IsOpen {q : E3 × E3 × E3 |
        (∀ l, frameVec q (coords (z l)) 0 ≠ 0 ∧ frameVec q (coords (z l)) 1 ≠ 0) ∧ M < Q q} := by
      refine IsOpen.and ?_ (isOpen_lt continuous_const hQc)
      simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun l => IsOpen.and ?_ ?_
      · exact isOpen_ne_fun ((continuous_coord 0).comp (continuous_frameVec _)) continuous_const
      · exact isOpen_ne_fun ((continuous_coord 1).comp (continuous_frameVec _)) continuous_const
    obtain ⟨q, ⟨hqadm, hqlt⟩, hqf, h1, h2, h3⟩ :=
      mem_closure_iff.mp (mem_closure_algFrames hp) _ hopen ⟨hadm, hlt'⟩
    have h4 := hQ q hqf h1 h2 h3 hqadm
    rw [hQdef] at hqlt
    exact absurd h4 (not_le.mpr hqlt)
  -- almost every frame satisfies the conditions
  have hae : ∀ᵐ p ∂haarFrame, Q p ≤ M := by
    have h1 : ∀ l, ∀ᵐ p ∂haarFrame, frameVec p (coords (z l)) 0 ≠ 0 := fun l =>
      measure_eq_zero_iff_ae_notMem.mp (hρ.measure_coord_eq_zero (hz l) 0)
    have h2 : ∀ l, ∀ᵐ p ∂haarFrame, frameVec p (coords (z l)) 1 ≠ 0 := fun l =>
      measure_eq_zero_iff_ae_notMem.mp (hρ.measure_coord_eq_zero (hz l) 1)
    filter_upwards [hρ.isFrame, ae_all_iff.mpr h1, ae_all_iff.mpr h2] with p hp h1 h2
    exact hreal p hp fun l => ⟨h1 l, h2 l⟩
  have hcosb : ∀ (l : Fin N) (p : E3 × E3 × E3),
      |∫ ξ, Real.cos ⟪ξ, frameVec p (coords (z l))⟫_ℝ ∂Λ| ≤ Λ.real Set.univ := by
    intro l p
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun ξ => ?_)).trans (by rw [one_mul])
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hQint : Integrable Q haarFrame := by
    refine Integrable.of_bound hQc.aestronglyMeasurable (∑ l, |β l| * Λ.real Set.univ)
      (Eventually.of_forall fun p => ?_)
    rw [hQdef, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hcosb l p) (abs_nonneg _)
  have hint : ∫ p, Q p ∂haarFrame ≤ M := by
    have h := integral_mono_ae hQint (integrable_const M) hae
    simpa using h
  -- exchange the integrals
  have hswap : ∀ l, ∫ p, (∫ ξ, Real.cos ⟪ξ, frameVec p (coords (z l))⟫_ℝ ∂Λ) ∂haarFrame =
      ∫ ξ, Real.sinc (‖ξ‖ * ‖z l‖) ∂Λ := by
    intro l
    have hc : Continuous fun q : (E3 × E3 × E3) × E3 =>
        Real.cos ⟪q.2, frameVec q.1 (coords (z l))⟫_ℝ :=
      Real.continuous_cos.comp
        (continuous_snd.inner ((continuous_frameVec (coords (z l))).comp continuous_fst))
    have hi : Integrable (Function.uncurry fun (p : E3 × E3 × E3) (ξ : E3) =>
        Real.cos ⟪ξ, frameVec p (coords (z l))⟫_ℝ) (haarFrame.prod Λ) :=
      Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
    rw [integral_integral_swap hi]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    exact integral_cos_inner_frameVec hρ ξ (z l)
  have hsum : ∫ p, Q p ∂haarFrame = ∑ l, β l * ∫ ξ, Real.sinc (‖ξ‖ * ‖z l‖) ∂Λ := by
    rw [hQdef]
    rw [integral_finsetSum _ fun l _ => ?_]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, hswap l]
    · refine Integrable.const_mul ?_ _
      exact Integrable.of_bound (continuous_integral_cos_inner Λ (z l)).aestronglyMeasurable
        (Λ.real Set.univ) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]
          exact hcosb l p)
  -- the law of the norm, with the missing mass at infinity
  have hnm : Measurable fun ξ : E3 => ‖ξ‖ := continuous_norm.measurable
  have h0 : (Λ.map fun ξ : E3 => ‖ξ‖) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hnm measurableSet_Iio]
    have he : (fun ξ : E3 => ‖ξ‖) ⁻¹' Set.Iio 0 = ∅ := by
      ext ξ
      simp [not_lt.mpr (norm_nonneg ξ)]
    rw [he, measure_empty]
  have h1 : (Λ.map fun ξ : E3 => ‖ξ‖) Set.univ ≤ 1 := by
    rw [Measure.map_apply hnm MeasurableSet.univ, Set.preimage_univ]
    exact hΛ1
  refine ⟨toTop (Λ.map fun ξ : E3 => ‖ξ‖), isProbabilityMeasure_toTop h1, ?_⟩
  have e : ∀ l, ∫ t, sincTop ‖z l‖ t ∂(toTop (Λ.map fun ξ : E3 => ‖ξ‖)) =
      ∫ ξ, Real.sinc (‖ξ‖ * ‖z l‖) ∂Λ := by
    intro l
    have hsm : AEStronglyMeasurable (fun t : ℝ => Real.sinc (t * ‖z l‖))
        (Λ.map fun ξ : E3 => ‖ξ‖) :=
      (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    rw [integral_toTop h0 h1 (norm_pos_iff.mpr (hz l)),
      integral_map (f := fun t : ℝ => Real.sinc (t * ‖z l‖)) hnm.aemeasurable hsm]
  simp only [e]
  rw [← hsum]
  exact hint

end UnitSquare
