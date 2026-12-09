module

public import UnitSquare.DualK3
public import UnitSquare.OAI.PlaneSpectrum.SpectralMeasure

/-!
# The spectral measure of the spin at the origin

Let `μ` be a translation-invariant law on the colourings of `K³`.  The translations act
unitarily on `L²(μ)`; the spectral measure of the spin at the origin for this representation is
a measure `spinMeasure` on the dual group `D3` of `K³` whose Fourier coefficients are the pair
correlations `corrK μ p = E[s₀ s_p]` (Bochner's theorem for this positive definite function).
If `μ` is invariant under the rotations of the first two coordinates, so is `spinMeasure`.
-/

@[expose] public section

open MeasureTheory
open OAI OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor
open scoped InnerProductSpace ComplexConjugate

namespace UnitSquare

noncomputable section

/-- The pair correlation of the spins at `0` and at `p`. -/
def corrK (μ : Measure (algPts → Bool)) (p : algPts) : ℝ := ∫ ω, spin (ω 0) * spin (ω p) ∂μ

theorem measurable_spin_ev (p : algPts) : Measurable fun ω : algPts → Bool => spin (ω p) :=
  measurable_spin.comp (measurable_pi_apply p)

/-- Translation by a point of `K³` as a measurable equivalence of the space of colourings. -/
def shiftEquivK (a : algPts) : (algPts → Bool) ≃ᵐ (algPts → Bool) where
  toFun := shiftK a
  invFun := shiftK (-a)
  left_inv ω := by
    funext z
    change ω (z + -a + a) = ω z
    rw [neg_add_cancel_right]
  right_inv ω := by
    funext z
    change ω (z + a + -a) = ω z
    rw [add_neg_cancel_right]
  measurable_toFun := measurable_shiftK a
  measurable_invFun := measurable_shiftK (-a)

section

variable (μ : Measure (algPts → Bool))

theorem shiftK_preserving (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (a : algPts) :
    MeasurePreserving (shiftK a) μ μ :=
  ⟨measurable_shiftK a, hsh a⟩

theorem shiftEquivK_preserving (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (a : algPts) :
    MeasurePreserving (shiftEquivK a) μ μ :=
  shiftK_preserving μ hsh a

/-- The pair correlation is even. -/
theorem corrK_neg (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (p : algPts) :
    corrK μ (-p) = corrK μ p := by
  have h := (shiftEquivK_preserving μ hsh p).integral_comp'
    (fun ω : algPts → Bool => spin (ω 0) * spin (ω (-p)))
  change ∫ ω, spin (ω (0 + p)) * spin (ω (-p + p)) ∂μ = corrK μ (-p) at h
  rw [← h, corrK]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change spin (ω (0 + p)) * spin (ω (-p + p)) = spin (ω 0) * spin (ω p)
  rw [zero_add, neg_add_cancel, mul_comm]

/-- The representation of `K³` on `L²(μ)` by translations. -/
def spinRep (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) :
    G3 →* unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun g := Koopman.unitary μ (shiftEquivK (Multiplicative.toAdd g))
    (shiftEquivK_preserving μ hsh (Multiplicative.toAdd g))
  map_one' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shiftK 0) (shiftK_preserving μ hsh 0) v = v
    have he : shiftK (0 : algPts) = id := by
      funext ω z
      change ω (z + 0) = ω z
      rw [add_zero]
    simp only [he, Lp.compMeasurePreserving_id_apply]
  map_mul' a b := by
    obtain ⟨p, rfl⟩ : ∃ p : algPts, gp p = a := ⟨Multiplicative.toAdd a, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : algPts, gp q = b := ⟨Multiplicative.toAdd b, rfl⟩
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shiftK (p + q)) (shiftK_preserving μ hsh (p + q)) v =
      Lp.compMeasurePreserving (shiftK p) (shiftK_preserving μ hsh p)
        (Lp.compMeasurePreserving (shiftK q) (shiftK_preserving μ hsh q) v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : shiftK (p + q) = shiftK q ∘ shiftK p := by
      funext ω z
      change ω (z + (p + q)) = ω (z + q + p)
      rw [add_comm p, add_assoc]
    simp only [he]

theorem spinRep_apply (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (p : algPts) (v : Lp ℂ 2 μ) :
    (spinRep μ hsh (gp p) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) v =
      Lp.compMeasurePreserving (shiftK p) (shiftK_preserving μ hsh p) v := rfl

theorem memLp_spin0 [IsFiniteMeasure μ] :
    MemLp (fun ω : algPts → Bool => ((spin (ω 0) : ℝ) : ℂ)) 2 μ :=
  MemLp.of_bound (Complex.measurable_ofReal.comp (measurable_spin_ev 0)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases spin_cases (ω 0) with h | h <;> rw [h] <;> norm_num)

variable [IsProbabilityMeasure μ]

/-- The spin at the origin as a vector of `L²(μ)`. -/
def spinVec : Lp ℂ 2 μ := (memLp_spin0 μ).toLp _

theorem inner_spinVec (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (p : algPts) :
    ⟪spinVec μ, (spinRep μ hsh (gp p) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (spinVec μ)⟫_ℂ =
      ((corrK μ p : ℝ) : ℂ) := by
  have h1 : ∀ᵐ ω ∂μ, (spinVec μ : (algPts → Bool) → ℂ) ω = ((spin (ω 0) : ℝ) : ℂ) :=
    (memLp_spin0 μ).coeFn_toLp
  have h3 : ∀ᵐ ω ∂μ, (spinVec μ : (algPts → Bool) → ℂ) (shiftK p ω) =
      ((spin (ω (0 + p)) : ℝ) : ℂ) :=
    (shiftK_preserving μ hsh p).quasiMeasurePreserving.ae
      (p := fun ω' => (spinVec μ : (algPts → Bool) → ℂ) ω' = ((spin (ω' 0) : ℝ) : ℂ)) h1
  have h2 : ∀ᵐ ω ∂μ, (Lp.compMeasurePreserving (shiftK p) (shiftK_preserving μ hsh p)
      (spinVec μ) : (algPts → Bool) → ℂ) ω = (spinVec μ : (algPts → Bool) → ℂ) (shiftK p ω) :=
    Lp.coeFn_compMeasurePreserving (spinVec μ) (shiftK_preserving μ hsh p)
  rw [spinRep_apply, L2.inner_def, corrK, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  rw [h2, h1, h3, zero_add, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

/-- **The spectral measure of the spin at the origin.** -/
def spinMeasure (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) : Measure D3 :=
  VectorMeasure.measure (CommutingSpectral.calculus (spinRep μ hsh)) (spinVec μ)

instance (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) : IsFiniteMeasure (spinMeasure μ hsh) := by
  dsimp [spinMeasure]
  infer_instance

instance (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) : (spinMeasure μ hsh).Regular := by
  dsimp [spinMeasure]
  infer_instance

/-- **Bochner's theorem for the pair correlation.** -/
theorem integral_ev3_spinMeasure (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) (p : algPts) :
    ∫ χ, (ev3 p χ : ℂ) ∂(spinMeasure μ hsh) = ((corrK μ p : ℝ) : ℂ) := by
  have h := VectorMeasure.integral_complex (CommutingSpectral.calculus (spinRep μ hsh))
    (spinVec μ) (CommutingSpectral.evaluation (G := G3) (gp p))
  rw [CommutingSpectral.calculus_evaluation (spinRep μ hsh) (gp p)] at h
  exact h.trans (inner_spinVec μ hsh p)

theorem corrK_zero : corrK μ 0 = 1 := by
  have h : ∀ ω : algPts → Bool, spin (ω 0) * spin (ω 0) = 1 := by
    intro ω
    rcases spin_cases (ω 0) with h | h <;> rw [h] <;> norm_num
  simp only [corrK, h, integral_const, smul_eq_mul, mul_one, probReal_univ]

theorem spinMeasure_real_univ (hsh : ∀ a : algPts, μ.map (shiftK a) = μ) :
    (spinMeasure μ hsh).real Set.univ = 1 := by
  have h := integral_ev3_spinMeasure μ hsh 0
  have e : ∀ χ : D3, (ev3 0 χ : ℂ) = 1 := by
    intro χ
    change ((χ 1 : Circle) : ℂ) = 1
    rw [map_one]
    rfl
  simp only [e, integral_const, Complex.real_smul, mul_one, corrK_zero μ] at h
  exact_mod_cast h

omit [IsProbabilityMeasure μ] in
/-- The pair correlation is invariant under the rotations of the first two coordinates. -/
theorem corrK_rotPt12
    (hrot : ∀ (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b), a ^ 2 + b ^ 2 = 1 →
      μ.map (rotK a b ha hb) = μ) (u : K) (p : algPts) :
    corrK μ (rotPt12 u p) = corrK μ p := by
  have ha : IsAlgebraic ℚ ((cosK u : F) : ℝ) := mem_algebraicClosure_iff.mp (cosK u).2
  have hb : IsAlgebraic ℚ ((sinK u : F) : ℝ) := mem_algebraicClosure_iff.mp (sinK u).2
  have hmap := hrot _ _ ha hb (cosK_sq_add_sinK_sq u)
  have e0 : (⟨rotZ (cosK u) (sinK u) ((0 : algPts) : E3),
      isAlgPt_rotZ ha hb (0 : algPts).2⟩ : algPts) = 0 :=
    algPts_ext (by simp [rotZ_apply_zero]) (by simp [rotZ_apply_one]) (by simp [rotZ_apply_two])
  have ep : (⟨rotZ (cosK u) (sinK u) (p : E3), isAlgPt_rotZ ha hb p.2⟩ : algPts) = rotPt12 u p :=
    Subtype.ext (coe_rotPt12 u p).symm
  have e1 : ∫ ω, spin (ω 0) * spin (ω p) ∂μ.map (rotK _ _ ha hb) =
      ∫ ω, spin (rotK _ _ ha hb ω 0) * spin (rotK _ _ ha hb ω p) ∂μ :=
    integral_map (measurable_rotK _ _ ha hb).aemeasurable
      ((measurable_spin_ev 0).mul (measurable_spin_ev p)).aestronglyMeasurable
  have e2 : corrK μ p = ∫ ω, spin (ω 0) * spin (ω p) ∂μ.map (rotK _ _ ha hb) := by
    rw [hmap]
    rfl
  rw [e2, e1]
  change ∫ ω, spin (ω 0) * spin (ω (rotPt12 u p)) ∂μ = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change spin (ω 0) * spin (ω (rotPt12 u p)) =
    spin (ω ⟨rotZ (cosK u) (sinK u) ((0 : algPts) : E3), isAlgPt_rotZ ha hb (0 : algPts).2⟩) *
      spin (ω ⟨rotZ (cosK u) (sinK u) (p : E3), isAlgPt_rotZ ha hb p.2⟩)
  rw [e0, ep]

/-- If the law is invariant under the rotations of the first two coordinates, so is the
spectral measure. -/
theorem spinMeasure_map_act12 (hsh : ∀ a : algPts, μ.map (shiftK a) = μ)
    (hrot : ∀ (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b), a ^ 2 + b ^ 2 = 1 →
      μ.map (rotK a b ha hb) = μ) (u : K) :
    (spinMeasure μ hsh).map (act12 u) = spinMeasure μ hsh := by
  have hm : Measurable (act12 u) := (continuous_act12 u).measurable
  have : IsFiniteMeasure ((spinMeasure μ hsh).map (act12 u)) := Measure.isFiniteMeasure_map _ _
  refine CommutingSpectral.measure_eq_of_fourier _ _ fun g => ?_
  obtain ⟨p, rfl⟩ : ∃ p : algPts, gp p = g := ⟨Multiplicative.toAdd g, rfl⟩
  have e1 : ∫ χ : D3, ((χ (gp p) : Circle) : ℂ) ∂(spinMeasure μ hsh).map (act12 u) =
      ∫ χ, (ev3 p (act12 u χ) : ℂ) ∂(spinMeasure μ hsh) :=
    integral_map hm.aemeasurable (continuous_ev3_coe p).measurable.aestronglyMeasurable
  have e2 : ∫ χ : D3, ((χ (gp p) : Circle) : ℂ) ∂(spinMeasure μ hsh) = ((corrK μ p : ℝ) : ℂ) :=
    integral_ev3_spinMeasure μ hsh p
  rw [e1, e2]
  simp only [ev3_act12]
  rw [integral_ev3_spinMeasure, corrK_rotPt12 μ hrot u p]

end

end

end UnitSquare
