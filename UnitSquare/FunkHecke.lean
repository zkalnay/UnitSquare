module

public import UnitSquare.FrameLaw
public import UnitSquare.HarmonicSubst
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Funk–Hecke formula for polynomials

For a Haar-random frame `p`, unit coordinate vectors `a, b`, an arbitrary polynomial `P` and a
homogeneous harmonic polynomial `Q` of degree `m`,

  `∫ P(p a) Q(p b) dρ = P_m(a · b) ∫ P(p₁) Q(p₁) dρ`

(`IsHaarFrame.funkHecke_poly`).  The proof moves `(a, b)` to the standard position by right
invariance, averages over the rotations about the first vector of the frame, and applies the
zonal mean value property `circ_harmonic_frame` inside the integral (Fubini).
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace Real

namespace UnitSquare

variable {ρ : Measure (E3 × E3 × E3)}

/-! ### Polynomials as functions on `ℝ³` -/

/-- A polynomial in three variables as a function on `ℝ³`. -/
noncomputable def pfun (Q : Poly) (x : E3) : ℝ := eval (coords x) Q

theorem continuous_coords : Continuous coords := continuous_pi continuous_coord

theorem continuous_pfun (Q : Poly) : Continuous (pfun Q) :=
  (MvPolynomial.continuous_eval Q).comp continuous_coords

@[simp] theorem pfun_add (P Q : Poly) (x : E3) : pfun (P + Q) x = pfun P x + pfun Q x :=
  map_add _ _ _

@[simp] theorem pfun_smul (c : ℝ) (Q : Poly) (x : E3) : pfun (c • Q) x = c * pfun Q x :=
  smul_eval _ _ _

@[simp] theorem pfun_mul (P Q : Poly) (x : E3) : pfun (P * Q) x = pfun P x * pfun Q x :=
  map_mul _ _ _

@[simp] theorem pfun_pow (P : Poly) (k : ℕ) (x : E3) : pfun (P ^ k) x = pfun P x ^ k :=
  map_pow _ _ _

theorem pfun_rsq (x : E3) : pfun rsq x = ‖x‖ ^ 2 := by
  rw [pfun, eval_rsq, ← real_inner_self_eq_norm_sq, inner_E3]
  rfl

theorem exists_bound_pfun (Q : Poly) : ∃ C : ℝ, ∀ x : E3, ‖x‖ = 1 → ‖pfun Q x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn
    (continuous_pfun Q).continuousOn
  exact ⟨C, fun x hx => hC x (mem_sphere_zero_iff_norm.mpr hx)⟩

/-! ### Integrability of continuous functions of the frame -/

theorem isCompact_ball3 : IsCompact (Metric.closedBall (0 : E3) 1 ×ˢ
    (Metric.closedBall (0 : E3) 1 ×ˢ Metric.closedBall (0 : E3) 1)) :=
  (isCompact_closedBall 0 1).prod ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))

theorem IsFrame.mem_ball3 {p : E3 × E3 × E3} (hp : IsFrame p.1 p.2.1 p.2.2) :
    p ∈ Metric.closedBall (0 : E3) 1 ×ˢ
      (Metric.closedBall (0 : E3) 1 ×ˢ Metric.closedBall (0 : E3) 1) :=
  ⟨mem_closedBall_zero_iff.mpr hp.normA.le, mem_closedBall_zero_iff.mpr hp.normB.le,
    mem_closedBall_zero_iff.mpr hp.normN.le⟩

theorem IsHaarFrame.integrable_of_continuous (hρ : IsHaarFrame ρ) {f : E3 × E3 × E3 → ℝ}
    (hf : Continuous f) : Integrable f ρ := by
  have := hρ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_ball3.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hρ.isFrame] with p hp using hC p hp.mem_ball3

theorem IsHaarFrame.integrable_prod_of_continuous (hρ : IsHaarFrame ρ)
    {f : ℝ × (E3 × E3 × E3) → ℝ} (hf : Continuous f) (a b : ℝ) :
    Integrable f ((volume.restrict (Set.Ioc a b)).prod ρ) := by
  have := hρ.isProbabilityMeasure
  have hK : IsCompact (Set.Icc a b ×ˢ (Metric.closedBall (0 : E3) 1 ×ˢ
      (Metric.closedBall (0 : E3) 1 ×ˢ Metric.closedBall (0 : E3) 1))) :=
    isCompact_Icc.prod isCompact_ball3
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ x ∂((volume.restrict (Set.Ioc a b)).prod ρ), x.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ x ∂((volume.restrict (Set.Ioc a b)).prod ρ), IsFrame x.2.1 x.2.2.1 x.2.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae hρ.isFrame
  filter_upwards [h1, h2] with x hx1 hx2
  exact hC x ⟨Set.Ioc_subset_Icc_self hx1, hx2.mem_ball3⟩

/-! ### The zonal mean value property on frames of `ℝ³` -/

theorem circle_mean_frame {u v w : E3} (h : IsFrame u v w) {z s : ℝ} (hzs : z ^ 2 + s ^ 2 = 1)
    {m : ℕ} {Q : Poly} (hQ : Q.IsHomogeneous m) (hL : lap Q = 0) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        pfun Q (z • u + (s * Real.cos θ) • v + (s * Real.sin θ) • w) =
      pfun Q u * legendre z m := by
  have key := circ_harmonic_frame (u := coords u) (v := coords v) (w := coords w)
    (fun i k => h.row i k) hzs hQ hL
  have e : ∀ θ : ℝ, coords (z • u + (s * Real.cos θ) • v + (s * Real.sin θ) • w) =
      fun i => coords u i * z + coords v i * (s * Real.cos θ) + coords w i * (s * Real.sin θ) := by
    intro θ
    funext i
    simp only [coords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [pfun, e]
  exact key

/-! ### The Funk–Hecke integrand -/

/-- The integrand `P(p₁) Q(z p₁ + s cos θ p₂ + s sin θ p₃)`. -/
noncomputable def fhIntegrand (P Q : Poly) (z s θ : ℝ) (p : E3 × E3 × E3) : ℝ :=
  pfun P p.1 * pfun Q (z • p.1 + (s * Real.cos θ) • p.2.1 + (s * Real.sin θ) • p.2.2)

theorem continuous_fhIntegrand (P Q : Poly) (z s : ℝ) :
    Continuous fun x : ℝ × (E3 × E3 × E3) => fhIntegrand P Q z s x.1 x.2 := by
  have h1 := continuous_pfun P
  have h2 := continuous_pfun Q
  unfold fhIntegrand
  fun_prop

theorem measurable_fhIntegrand (P Q : Poly) (z s θ : ℝ) : Measurable (fhIntegrand P Q z s θ) := by
  have h1 := continuous_pfun P
  have h2 := continuous_pfun Q
  have : Continuous (fhIntegrand P Q z s θ) := by
    unfold fhIntegrand
    fun_prop
  exact this.measurable

theorem fhIntegrand_zero_act_rot (P Q : Poly) (z s θ : ℝ) (p : E3 × E3 × E3) :
    fhIntegrand P Q z s 0
        (act p ![1, 0, 0] ![0, Real.cos θ, Real.sin θ] ![0, -Real.sin θ, Real.cos θ]) =
      fhIntegrand P Q z s θ p := by
  have e1 : frameVec p ![1, 0, 0] = p.1 := by
    rw [frameVec_vec]; simp
  have e2 : frameVec p ![0, Real.cos θ, Real.sin θ] = Real.cos θ • p.2.1 + Real.sin θ • p.2.2 := by
    rw [frameVec_vec]; simp
  simp only [fhIntegrand, act_fst, act_snd_fst, act_snd_snd, e1, e2, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, zero_smul, add_zero]
  congr 2
  module

theorem fhIntegrand_zero_act_pair (P Q : Poly) {z s : ℝ} {a b b' c : Coord}
    (hb : b = z • a + s • b') (p : E3 × E3 × E3) :
    fhIntegrand P Q z s 0 (act p a b' c) = pfun P (frameVec p a) * pfun Q (frameVec p b) := by
  simp only [fhIntegrand, act_fst, act_snd_fst, act_snd_snd, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, zero_smul, add_zero]
  rw [hb, frameVec_add, frameVec_smul, frameVec_smul]

theorem IsHaarFrame.integral_fhIntegrand (hρ : IsHaarFrame ρ) (P Q : Poly) (z s θ : ℝ) :
    ∫ p, fhIntegrand P Q z s θ p ∂ρ = ∫ p, fhIntegrand P Q z s 0 p ∂ρ := by
  rw [← hρ.integral_act (rotCoordFrame θ) (measurable_fhIntegrand P Q z s 0)]
  simp only [fhIntegrand_zero_act_rot]

/-- **Funk–Hecke for polynomials.** -/
theorem IsHaarFrame.funkHecke_poly (hρ : IsHaarFrame ρ) {a b : Coord} (ha : dot a a = 1)
    (hb : dot b b = 1) (P : Poly) {m : ℕ} {Q : Poly} (hQ : Q.IsHomogeneous m) (hL : lap Q = 0) :
    ∫ p, pfun P (frameVec p a) * pfun Q (frameVec p b) ∂ρ =
      legendre (dot a b) m * ∫ p, pfun P p.1 * pfun Q p.1 ∂ρ := by
  have := hρ.isProbabilityMeasure
  obtain ⟨b', c, hq, hbz⟩ := exists_coordFrame_pair ha hb
  generalize hz : dot a b = z at hbz ⊢
  generalize hs : √(1 - z ^ 2) = s at hbz
  have hzs : z ^ 2 + s ^ 2 = 1 := by
    have h1 : z ^ 2 ≤ 1 := hz ▸ dot_sq_le_one ha hb
    have h2 := Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by linarith)
    rw [hs] at h2
    linarith
  have hπ : (2 * π) ≠ 0 := by positivity
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  -- standard position
  have step1 : ∫ p, pfun P (frameVec p a) * pfun Q (frameVec p b) ∂ρ =
      ∫ p, fhIntegrand P Q z s 0 p ∂ρ := by
    rw [← hρ.integral_act hq (measurable_fhIntegrand P Q z s 0)]
    simp only [fhIntegrand_zero_act_pair P Q hbz]
  -- Fubini
  have hint : Integrable (Function.uncurry (fhIntegrand P Q z s))
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod ρ) :=
    hρ.integrable_prod_of_continuous (continuous_fhIntegrand P Q z s) 0 (2 * π)
  have swap := integral_integral_swap (μ := volume.restrict (Set.Ioc 0 (2 * π))) (ν := ρ)
    (f := fhIntegrand P Q z s) hint
  have lhs : ∫ θ in Set.Ioc 0 (2 * π), ∫ p, fhIntegrand P Q z s θ p ∂ρ =
      2 * π * ∫ p, fhIntegrand P Q z s 0 p ∂ρ := by
    simp only [hρ.integral_fhIntegrand P Q z s]
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have rhs : ∫ p, (∫ θ in Set.Ioc 0 (2 * π), fhIntegrand P Q z s θ p) ∂ρ =
      ∫ p, 2 * π * (legendre z m * (pfun P p.1 * pfun Q p.1)) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [hρ.isFrame] with p hp
    have hm := circle_mean_frame hp hzs hQ hL
    have hm' : ∫ θ in (0 : ℝ)..2 * π,
        pfun Q (z • p.1 + (s * Real.cos θ) • p.2.1 + (s * Real.sin θ) • p.2.2) =
        2 * π * (pfun Q p.1 * legendre z m) := by
      rw [← hm]; field_simp
    rw [← intervalIntegral.integral_of_le hle]
    simp only [fhIntegrand]
    rw [intervalIntegral.integral_const_mul, hm']
    ring
  have key : 2 * π * ∫ p, fhIntegrand P Q z s 0 p ∂ρ =
      2 * π * (legendre z m * ∫ p, pfun P p.1 * pfun Q p.1 ∂ρ) := by
    rw [← lhs, swap, rhs, integral_const_mul, integral_const_mul]
  rw [step1]
  exact mul_left_cancel₀ hπ key

end UnitSquare
