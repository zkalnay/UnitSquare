module

public import UnitSquare.FrameLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Existence of the Haar frame law

`haarFrame` is the law of the Gram–Schmidt orthonormalisation of three independent vectors
which are uniformly distributed in the unit ball of `ℝ³`.  It is a Haar frame law
(`isHaarFrame_haarFrame`), so `IsHaarFrame` is not vacuous and Theorem 3 has content.

Its first two vectors are the Gram–Schmidt pair of the first two of the three vectors, which
connects `haarFrame` with the notion of null set of poses used in `AvoidsAE`
(`haarFrame_ae_of_gramSchmidt`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### Gram–Schmidt for three vectors -/

/-- The unit vector along `a` (and `0` for `a = 0`). -/
noncomputable def unitVec (a : E3) : E3 := ‖a‖⁻¹ • a

theorem measurable_unitVec : Measurable unitVec := by
  unfold unitVec
  fun_prop

theorem norm_unitVec {a : E3} (ha : a ≠ 0) : ‖unitVec a‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

theorem norm_smul_unitVec (a : E3) : ‖a‖ • unitVec a = a := by
  by_cases ha : a = 0
  · simp [ha, unitVec]
  · rw [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]

theorem unitVec_map (R : E3 ≃ₗᵢ[ℝ] E3) (a : E3) : unitVec (R a) = R (unitVec a) := by
  rw [unitVec, unitVec, R.norm_map, map_smul]

/-- The residual of `b` after removing its component along `u`. -/
noncomputable def resid (u b : E3) : E3 := b - ⟪u, b⟫_ℝ • u

theorem measurable_resid : Measurable fun t : E3 × E3 => resid t.1 t.2 := by
  unfold resid
  fun_prop

theorem inner_resid {u : E3} (hu : ‖u‖ = 1) (b : E3) : ⟪u, resid u b⟫_ℝ = 0 := by
  rw [resid, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem inner_resid_of_orth {u v : E3} (huv : ⟪u, v⟫_ℝ = 0) {x : E3} (hx : ⟪u, x⟫_ℝ = 0) :
    ⟪u, resid v x⟫_ℝ = 0 := by
  rw [resid, inner_sub_right, real_inner_smul_right, hx, huv]
  ring

theorem resid_map (R : E3 ≃ₗᵢ[ℝ] E3) (u b : E3) : resid (R u) (R b) = R (resid u b) := by
  rw [resid, resid, R.inner_map_map, map_sub, map_smul]

/-- Gram–Schmidt for two vectors. -/
noncomputable def gs2 (t : E3 × E3) : E3 × E3 :=
  (unitVec t.1, unitVec (resid (unitVec t.1) t.2))

/-- Gram–Schmidt for three vectors. -/
noncomputable def gs3 (t : (E3 × E3) × E3) : E3 × E3 × E3 :=
  ((gs2 t.1).1, (gs2 t.1).2, unitVec (resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2)))

theorem measurable_gs2 : Measurable gs2 := by
  have h1 := measurable_unitVec
  have h2 := measurable_resid
  have h3 : Measurable fun t : E3 × E3 => resid (unitVec t.1) t.2 :=
    h2.comp ((h1.comp measurable_fst).prodMk measurable_snd)
  exact (h1.comp measurable_fst).prodMk (h1.comp h3)

theorem measurable_gs3 : Measurable gs3 := by
  have h1 := measurable_unitVec
  have h2 := measurable_resid
  have g1 : Measurable fun t : (E3 × E3) × E3 => (gs2 t.1).1 :=
    measurable_fst.comp (measurable_gs2.comp measurable_fst)
  have g2 : Measurable fun t : (E3 × E3) × E3 => (gs2 t.1).2 :=
    measurable_snd.comp (measurable_gs2.comp measurable_fst)
  have r1 : Measurable fun t : (E3 × E3) × E3 => resid (gs2 t.1).1 t.2 :=
    h2.comp (g1.prodMk measurable_snd)
  have r2 : Measurable fun t : (E3 × E3) × E3 => resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2) :=
    h2.comp (g2.prodMk r1)
  exact g1.prodMk (g2.prodMk (h1.comp r2))

/-- The first two vectors are linearly independent. -/
def Nondeg2 (t : E3 × E3) : Prop := t.1 ≠ 0 ∧ resid (unitVec t.1) t.2 ≠ 0

/-- The three vectors are linearly independent. -/
def Nondeg3 (t : (E3 × E3) × E3) : Prop :=
  Nondeg2 t.1 ∧ resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2) ≠ 0

theorem Nondeg2.orthonormal {t : E3 × E3} (h : Nondeg2 t) :
    ‖(gs2 t).1‖ = 1 ∧ ‖(gs2 t).2‖ = 1 ∧ ⟪(gs2 t).1, (gs2 t).2⟫_ℝ = 0 := by
  have hu : ‖unitVec t.1‖ = 1 := norm_unitVec h.1
  refine ⟨hu, norm_unitVec h.2, ?_⟩
  show ⟪unitVec t.1, ‖resid (unitVec t.1) t.2‖⁻¹ • resid (unitVec t.1) t.2⟫_ℝ = 0
  rw [real_inner_smul_right, inner_resid hu, mul_zero]

theorem Nondeg2.isGramSchmidt {t : E3 × E3} (h : Nondeg2 t) :
    IsGramSchmidt t.1 t.2 (gs2 t).1 (gs2 t).2 := by
  obtain ⟨h1, h2, h3⟩ := h.orthonormal
  refine ⟨h1, h2, h3, ⟨‖t.1‖, norm_pos_iff.mpr h.1, (norm_smul_unitVec t.1).symm⟩,
    ⟪unitVec t.1, t.2⟫_ℝ, ‖resid (unitVec t.1) t.2‖, norm_pos_iff.mpr h.2, ?_⟩
  show t.2 = ⟪unitVec t.1, t.2⟫_ℝ • unitVec t.1 +
    ‖resid (unitVec t.1) t.2‖ • unitVec (resid (unitVec t.1) t.2)
  rw [norm_smul_unitVec, resid]
  abel

theorem Nondeg3.isFrame {t : (E3 × E3) × E3} (h : Nondeg3 t) :
    IsFrame (gs3 t).1 (gs3 t).2.1 (gs3 t).2.2 := by
  obtain ⟨h1, h2, h3⟩ := h.1.orthonormal
  have h3' : ⟪(gs2 t.1).2, (gs2 t.1).1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
  refine ⟨h1, h2, norm_unitVec h.2, h3, ?_, ?_⟩
  · show ⟪(gs2 t.1).1, unitVec (resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2))⟫_ℝ = 0
    rw [unitVec, real_inner_smul_right, inner_resid_of_orth h3 (inner_resid h1 _), mul_zero]
  · show ⟪(gs2 t.1).2, unitVec (resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2))⟫_ℝ = 0
    rw [unitVec, real_inner_smul_right, inner_resid h2, mul_zero]

theorem gs3_map (R : E3 ≃ₗᵢ[ℝ] E3) (t : (E3 × E3) × E3) :
    gs3 ((R t.1.1, R t.1.2), R t.2) = (R (gs3 t).1, R (gs3 t).2.1, R (gs3 t).2.2) := by
  simp only [gs3, gs2, unitVec_map, resid_map]

/-! ### Linearly dependent triples are null -/

theorem span_pair_ne_top (u v : E3) : Submodule.span ℝ {u, v} ≠ ⊤ := by
  intro h
  have h1 := finrank_span_le_ncard (R := ℝ) ({u, v} : Set E3) (Set.toFinite _)
  rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
  have h2 : ({u, v} : Set E3).ncard ≤ 2 := by
    calc ({u, v} : Set E3).ncard ≤ ({v} : Set E3).ncard + 1 := Set.ncard_insert_le u {v}
      _ = 2 := by rw [Set.ncard_singleton]
  omega

theorem measurableSet_nondeg2 : MeasurableSet {t : E3 × E3 | Nondeg2 t} := by
  have h3 : Measurable fun t : E3 × E3 => resid (unitVec t.1) t.2 :=
    measurable_resid.comp ((measurable_unitVec.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_fst (measurableSet_singleton (0 : E3)).compl).inter
    (h3 (measurableSet_singleton (0 : E3)).compl)

theorem measurableSet_nondeg3 : MeasurableSet {t : (E3 × E3) × E3 | Nondeg3 t} := by
  have g1 : Measurable fun t : (E3 × E3) × E3 => (gs2 t.1).1 :=
    measurable_fst.comp (measurable_gs2.comp measurable_fst)
  have g2 : Measurable fun t : (E3 × E3) × E3 => (gs2 t.1).2 :=
    measurable_snd.comp (measurable_gs2.comp measurable_fst)
  have r1 : Measurable fun t : (E3 × E3) × E3 => resid (gs2 t.1).1 t.2 :=
    measurable_resid.comp (g1.prodMk measurable_snd)
  have r2 : Measurable fun t : (E3 × E3) × E3 => resid (gs2 t.1).2 (resid (gs2 t.1).1 t.2) :=
    measurable_resid.comp (g2.prodMk r1)
  exact (measurable_fst measurableSet_nondeg2).inter
    (r2 (measurableSet_singleton (0 : E3)).compl)

theorem ae_nondeg2 : ∀ᵐ t ∂(volume : Measure (E3 × E3)), Nondeg2 t := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae measurableSet_nondeg2]
  have h0 : ∀ᵐ a ∂(volume : Measure E3), a ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with a ha
  have hnull : volume {b : E3 | resid (unitVec a) b = 0} = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ (span_pair_ne_top a a))
    intro b hb
    have hb' : b = ⟪unitVec a, b⟫_ℝ • unitVec a := sub_eq_zero.mp hb
    rw [hb', unitVec]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro b hb
  by_contra hne
  exact hb ⟨ha, hne⟩

theorem ae_nondeg3 : ∀ᵐ t ∂(volume : Measure ((E3 × E3) × E3)), Nondeg3 t := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae measurableSet_nondeg3]
  filter_upwards [ae_nondeg2] with ab hab
  have hnull : volume {c : E3 | resid (gs2 ab).2 (resid (gs2 ab).1 c) = 0} = 0 := by
    refine measure_mono_null ?_
      (Measure.addHaar_submodule volume _ (span_pair_ne_top (gs2 ab).1 (gs2 ab).2))
    intro c hc
    have h1 : resid (gs2 ab).1 c = ⟪(gs2 ab).2, resid (gs2 ab).1 c⟫_ℝ • (gs2 ab).2 :=
      sub_eq_zero.mp hc
    have h2 : c = ⟪(gs2 ab).1, c⟫_ℝ • (gs2 ab).1 + resid (gs2 ab).1 c := by
      rw [resid]; abel
    rw [h2, h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro c hc
  by_contra hne
  exact hc ⟨hab, hne⟩

/-! ### The uniform law on the unit ball -/

/-- The uniform probability measure on the unit ball of `ℝ³`. -/
noncomputable def ballLaw : Measure E3 :=
  (volume (Metric.ball (0 : E3) 1))⁻¹ • volume.restrict (Metric.ball (0 : E3) 1)

instance : IsProbabilityMeasure ballLaw := ⟨by
  simp only [ballLaw, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne⟩

theorem ballLaw_absolutelyContinuous : ballLaw ≪ (volume : Measure E3) :=
  Measure.AbsolutelyContinuous.mk fun s hs h => by
    simp only [ballLaw, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    rw [measure_mono_null Set.inter_subset_left h, mul_zero]

theorem ballLaw_map (R : E3 ≃ₗᵢ[ℝ] E3) : ballLaw.map R = ballLaw := by
  have hp := (LinearIsometryEquiv.measurePreserving R).restrict_preimage
    (s := Metric.ball (0 : E3) 1) measurableSet_ball
  have e : R ⁻¹' Metric.ball (0 : E3) 1 = Metric.ball 0 1 := by
    ext x
    simp
  rw [e] at hp
  rw [ballLaw, Measure.map_smul, hp.map_eq]
  exact R.continuous.measurable.aemeasurable

/-! ### The Haar frame law -/

/-- The law of the Gram–Schmidt frame of three independent uniform points of the unit ball. -/
noncomputable def haarFrame : Measure (E3 × E3 × E3) :=
  ((ballLaw.prod ballLaw).prod ballLaw).map gs3

theorem ballLaw3_absolutelyContinuous :
    (ballLaw.prod ballLaw).prod ballLaw ≪ (volume : Measure ((E3 × E3) × E3)) :=
  (ballLaw_absolutelyContinuous.prod ballLaw_absolutelyContinuous).prod
    ballLaw_absolutelyContinuous

/-- **Existence of the Haar frame law.** -/
theorem isHaarFrame_haarFrame : IsHaarFrame haarFrame := by
  refine ⟨?_, ?_, ?_⟩
  · unfold haarFrame
    infer_instance
  · rw [haarFrame, ae_map_iff measurable_gs3.aemeasurable measurableSet_frames]
    filter_upwards [ballLaw3_absolutelyContinuous.ae_le ae_nondeg3] with t ht using ht.isFrame
  · intro R
    have hR : MeasurePreserving R ballLaw ballLaw := ⟨R.continuous.measurable, ballLaw_map R⟩
    have hR3 := (hR.prod hR).prod hR
    have hm : Measurable fun p : E3 × E3 × E3 => (R p.1, R p.2.1, R p.2.2) := by
      have := R.continuous.measurable
      fun_prop
    have e : (fun p : E3 × E3 × E3 => (R p.1, R p.2.1, R p.2.2)) ∘ gs3 =
        gs3 ∘ Prod.map (Prod.map R R) R := by
      funext t
      exact (gs3_map R t).symm
    rw [haarFrame, Measure.map_map hm measurable_gs3, e,
      ← Measure.map_map measurable_gs3 hR3.measurable, hR3.map_eq]

theorem exists_isHaarFrame : ∃ ρ : Measure (E3 × E3 × E3), IsHaarFrame ρ :=
  ⟨haarFrame, isHaarFrame_haarFrame⟩

/-- A property of orthonormal pairs which holds for the Gram–Schmidt pair of Lebesgue-almost
every pair of vectors holds for the first two vectors of almost every Haar frame. -/
theorem haarFrame_ae_of_gramSchmidt {Q : E3 → E3 → Prop}
    (hQ : MeasurableSet {uv : E3 × E3 | Q uv.1 uv.2})
    (h : ∀ᵐ ab ∂(volume : Measure (E3 × E3)),
      ∀ u v : E3, IsGramSchmidt ab.1 ab.2 u v → Q u v) :
    ∀ᵐ p ∂haarFrame, Q p.1 p.2.1 := by
  have hm : Measurable fun p : E3 × E3 × E3 => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hQ' : MeasurableSet {p : E3 × E3 × E3 | Q p.1 p.2.1} := hm hQ
  rw [haarFrame, ae_map_iff measurable_gs3.aemeasurable hQ']
  have h2 : ∀ᵐ ab ∂(ballLaw.prod ballLaw), Q (gs2 ab).1 (gs2 ab).2 := by
    refine (ballLaw_absolutelyContinuous.prod ballLaw_absolutelyContinuous).ae_le ?_
    rw [← Measure.volume_eq_prod]
    filter_upwards [h, ae_nondeg2] with ab h1 h2 using h1 _ _ h2.isGramSchmidt
  exact Measure.quasiMeasurePreserving_fst.ae h2

end UnitSquare
