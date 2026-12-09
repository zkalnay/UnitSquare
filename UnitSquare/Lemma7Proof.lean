module

public import UnitSquare.Wild
public import UnitSquare.SpinSpectrum
public import UnitSquare.MeanMeasure
public import UnitSquare.RotationAverage

/-!
# Lemma 7: the rotation-averaging theorem of Hoff, Hu and Liu

`lemma7_proof : Lemma7`, the statement that the paper cites as Lemma 7.  The proof follows
Section 2 of Hoff, Hu and Liu (arXiv:2611.14131, Lemmas 16–18 and Theorem 19) in dimension
three, for one observable.  Let `μ` be a law on the
colourings of `K³`, invariant under the translations and under the rotations of the first two
coordinates with entries in `K`, and `C(p) = E[s₀ s_p]` (`corrK μ p`).

* **Spectral measure** (`SpinSpectrum.lean`).  `C(p) = ∫ χ(p) dλ(χ)` for a measure `λ` on the
  compact dual of `K³`, invariant under the rotations of the first two coordinates.
* **Lemma 17** (`integral_A12_ev3`).  If `(p₁, p₂) ≠ 0` then `C(p) = ∫_{A12} χ(p) dλ`, where
  `A12` is the set of characters continuous on the plane of the first two coordinates.  This
  uses the uniqueness theorem for rotation-invariant measures (`Wild.lean`).
* **Lemma 18** (`tauK` and the lemmas about it).  Let `τ` be the average, for an invariant mean
  on the rotations of the plane `(1,3)`, of the rotated copies of `λ` restricted to `A12`.
  It is invariant under these rotations and carried by the characters continuous on the second
  axis.  By the uniqueness theorem again, if `p₂ ≠ 0` and `(p₁, p₃) ≠ 0`, the average of
  `C(U p)` over the rotations `U` of the plane `(1,3)` is `∫ cos⟨ξ, p⟩ dΛ(ξ)`, where `Λ` is the
  part of `τ` on the continuous characters, a measure on `ℝ³` of mass at most `1`.
* **Theorem 19** (`lemma7_proof`).  Averaging the hypothesis over the rotations of the plane
  `(1,3)` gives `∑ β_l ∫ cos⟨ξ, R z_l⟩ dΛ ≤ M` for the rotations `R` with algebraic entries for
  which the `R z_l` satisfy the nonvanishing conditions; `RotationAverage.lean` concludes.

Instead of a Følner sequence and a weak limit, the average uses an invariant mean and the
Riesz–Markov theorem (`MeanMeasure.lean`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open OAI OAI.PlaneFiveColor.Spectral
open scoped InnerProductSpace ENNReal

namespace UnitSquare

noncomputable section

/-! ### An invariant mean on the algebraic circle group -/

theorem BddFun.comp_fun {I J : Type*} {f : I → ℝ} (hf : BddFun f) (φ : J → I) :
    BddFun fun j => f (φ j) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun j => hB _⟩

theorem exists_invariant_mean_K : ∃ Mn : (K → ℝ) → ℝ, IsMean Mn ∧
    ∀ g : K → ℝ, BddFun g → ∀ w : K, Mn (fun u => g (u * w)) = Mn g := by
  obtain ⟨M₀, hM₀, hinv⟩ := exists_invariant_mean (Additive K)
  refine ⟨fun g => M₀ fun t => g (Additive.toMul t), ⟨?_, ?_, ?_, hM₀.one⟩, ?_⟩
  · intro f g hf hg
    exact hM₀.add _ _ (hf.comp_fun _) (hg.comp_fun _)
  · intro c f hf
    exact hM₀.smul c _ (hf.comp_fun _)
  · intro f hf h0
    exact hM₀.nonneg _ (hf.comp_fun _) fun t => h0 _
  · intro g hg w
    exact hinv (fun t => g (Additive.toMul t)) (hg.comp_fun _) (Additive.ofMul w)

/-! ### Rotations of `ℝ³` in the plane of the first and third coordinates -/

/-- The map `(x₀, x₁, x₂) ↦ (a x₀ - b x₂, x₁, b x₀ + a x₂)`. -/
def rotY (a b : ℝ) (x : E3) : E3 := !₂[a * x 0 - b * x 2, x 1, b * x 0 + a * x 2]

theorem rotY_apply_zero (a b : ℝ) (x : E3) : rotY a b x 0 = a * x 0 - b * x 2 := rfl
theorem rotY_apply_one (a b : ℝ) (x : E3) : rotY a b x 1 = x 1 := rfl
theorem rotY_apply_two (a b : ℝ) (x : E3) : rotY a b x 2 = b * x 0 + a * x 2 := rfl

theorem rotY_add (a b : ℝ) (x y : E3) : rotY a b (x + y) = rotY a b x + rotY a b y := by
  refine E3_ext ?_ ?_ ?_
  · simp only [PiLp.add_apply, rotY_apply_zero]
    ring
  · simp only [PiLp.add_apply, rotY_apply_one]
  · simp only [PiLp.add_apply, rotY_apply_two]
    ring

theorem rotY_smul (a b : ℝ) (r : ℝ) (x : E3) : rotY a b (r • x) = r • rotY a b x := by
  refine E3_ext ?_ ?_ ?_
  · simp only [PiLp.smul_apply, rotY_apply_zero, smul_eq_mul]
    ring
  · simp only [PiLp.smul_apply, rotY_apply_one, smul_eq_mul]
  · simp only [PiLp.smul_apply, rotY_apply_two, smul_eq_mul]
    ring

theorem inner_rotY {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (x y : E3) :
    ⟪rotY a b x, rotY a b y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_E3, inner_E3]
  simp only [rotY_apply_zero, rotY_apply_one, rotY_apply_two]
  linear_combination (x 0 * y 0 + x 2 * y 2) * h

/-- The rotation `rotY a b` as a linear isometry. -/
def rotYL (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : E3 →ₗᵢ[ℝ] E3 where
  toFun := rotY a b
  map_add' := rotY_add a b
  map_smul' := rotY_smul a b
  norm_map' x := by
    have h1 := inner_rotY h x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem coe_rotPt13 (u : K) (p : algPts) :
    (rotPt13 u p : E3) = rotY (cosK u) (sinK u) p := E3_ext rfl rfl rfl

theorem isAlgPt_rotY {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) {x : E3}
    (hx : IsAlgPt x) : IsAlgPt (rotY a b x) := by
  intro i
  fin_cases i
  · exact (ha.mul (hx 0)).sub (hb.mul (hx 2))
  · exact hx 1
  · exact (hb.mul (hx 0)).add (ha.mul (hx 2))

/-- A linear isometry of `ℝ³` has determinant `1` or `-1`. -/
theorem det_linearIsometry (R : E3 →ₗᵢ[ℝ] E3) :
    LinearMap.det R.toLinearMap = 1 ∨ LinearMap.det R.toLinearMap = -1 := by
  let a : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ
  let R' : E3 ≃ₗᵢ[ℝ] E3 := R.toLinearIsometryEquiv rfl
  have h := a.det_to_matrix_orthonormalBasis_real (a.map R')
  have e : a.toBasis.det (a.map R') = LinearMap.det R.toLinearMap := by
    have h1 := a.toBasis.det_comp R.toLinearMap a
    rw [show a.toBasis.det (a : Fin 3 → E3) = 1 from by
      have := a.toBasis.det_self
      simpa using this, mul_one] at h1
    rw [← h1]
    congr 1
  rwa [e] at h

/-- The image of an algebraic point under a frame with algebraic entries. -/
theorem isAlgPt_frameVec {p : E3 × E3 × E3} (h1 : IsAlgPt p.1) (h2 : IsAlgPt p.2.1)
    (h3 : IsAlgPt p.2.2) {x : E3} (hx : IsAlgPt x) : IsAlgPt (frameVec p (coords x)) := by
  intro i
  change IsAlgebraic ℚ (x 0 * p.1 i + x 1 * p.2.1 i + x 2 * p.2.2 i)
  exact (((hx 0).mul (h1 i)).add ((hx 1).mul (h2 i))).add ((hx 2).mul (h3 i))

/-! ### Lemma 17 -/

theorem integrable_ev3 (τ : Measure D3) [IsFiniteMeasure τ] (p : algPts) :
    Integrable (fun χ : D3 => (ev3 p χ : ℂ)) τ :=
  (continuous_ev3_coe p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem abs_corrK_le (μ : Measure (algPts → Bool)) [IsProbabilityMeasure μ] (p : algPts) :
    |corrK μ p| ≤ 1 := by
  rw [corrK, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  rcases spin_cases (ω 0) with h | h <;> rcases spin_cases (ω p) with h' | h' <;>
    rw [h, h'] <;> norm_num

section

variable (μ : Measure (algPts → Bool)) [IsProbabilityMeasure μ]
  (hsh : ∀ a : algPts, μ.map (shiftK a) = μ)
  (hrot : ∀ (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b), a ^ 2 + b ^ 2 = 1 →
    μ.map (rotK a b ha hb) = μ)

include hrot in
/-- **Lemma 17 of Hoff, Hu and Liu.**  Away from the third axis the pair correlation is the
Fourier transform of the part of the spectral measure on the characters continuous on the
plane of the first two coordinates. -/
theorem integral_A12_ev3 (p : algPts) (hp : coordF p 0 ≠ 0 ∨ coordF p 1 ≠ 0) :
    ∫ χ in A12, (ev3 p χ : ℂ) ∂(spinMeasure μ hsh) = ((corrK μ p : ℝ) : ℂ) := by
  have h0 := integral_compl_eval_eq_zero (spinMeasure μ hsh) res12 act12
    continuous_res12.measurable
    (fun u => ⟨(continuous_act12 u).measurable, spinMeasure_map_act12 μ hsh hrot u⟩) res12_act12
    (φ := fun χ => (ev3 (mkPt 0 0 (coordF p 2)) χ : ℂ)) (continuous_ev3_coe _).measurable
    (fun χ => (Circle.norm_coe _).le)
    (fun u χ => by rw [ev3_act12, rotPt12_axis3])
    (e := cplx (coordF p 0) (coordF p 1)) (cplx_ne_zero hp)
  have e1 : ∀ χ : D3, (ev3 (mkPt 0 0 (coordF p 2)) χ : ℂ) *
      (eval (cplx (coordF p 0) (coordF p 1)) (res12 χ) : ℂ) = (ev3 p χ : ℂ) := by
    intro χ
    rw [ev3_split12 p χ, Circle.coe_mul, mul_comm]
    rfl
  simp only [e1] at h0
  have h0' : ∫ χ in A12ᶜ, (ev3 p χ : ℂ) ∂(spinMeasure μ hsh) = 0 := h0
  have h1 := integral_add_compl measurableSet_A12 (integrable_ev3 (spinMeasure μ hsh) p)
  rw [h0', add_zero] at h1
  rw [h1, integral_ev3_spinMeasure]

/-! ### Lemma 18 -/

variable {Mn : (K → ℝ) → ℝ} (hMn : IsMean Mn)

/-- The average over the rotations of the plane `(1,3)` of the part of the spectral measure on
the characters continuous on the plane `(1,2)`. -/
def tauK : Measure D3 :=
  meanMeasure hMn act13 continuous_act13 ((spinMeasure μ hsh).restrict A12)

instance : IsFiniteMeasure (tauK μ hsh hMn) := by
  dsimp [tauK]
  infer_instance

include hrot in
theorem integral_re_ev3_tauK (p : algPts) (hp : coordF p 1 ≠ 0) :
    ∫ χ, (ev3 p χ : ℂ).re ∂(tauK μ hsh hMn) = Mn fun u => corrK μ (rotPt13 u p) := by
  have h := integral_meanMeasure hMn act13 continuous_act13 ((spinMeasure μ hsh).restrict A12)
    ⟨fun χ => (ev3 p χ : ℂ).re, Complex.continuous_re.comp (continuous_ev3_coe p)⟩
  simp only [ContinuousMap.coe_mk] at h
  rw [tauK, h]
  congr 1
  funext u
  have hi := (integrable_ev3 (spinMeasure μ hsh) (rotPt13 u p)).restrict (s := A12)
  have h2 := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at h2
  change ∫ χ in A12, (ev3 (rotPt13 u p) χ : ℂ).re ∂(spinMeasure μ hsh) = _
  rw [h2, integral_A12_ev3 μ hsh hrot (rotPt13 u p) (Or.inr hp), Complex.ofReal_re]

/-- The averaged measure is invariant under the rotations of the plane `(1,3)`. -/
theorem tauK_map_act13
    (hMinv : ∀ g : K → ℝ, BddFun g → ∀ w : K, Mn (fun u => g (u * w)) = Mn g) (w : K) :
    (tauK μ hsh hMn).map (act13 w) = tauK μ hsh hMn :=
  meanMeasure_map_eq hMn act13 continuous_act13 _ (continuous_act13 w) (fun u => u * w)
    (fun u χ => (act13_mul u w χ).symm) (fun F hF => hMinv F hF w)

instance : Countable DiscreteF := by
  have hF : Countable F := by
    apply Set.Countable.to_subtype
    have heq : (algebraicClosure ℚ ℝ : Set ℝ) = {x | IsAlgebraic ℚ x} := by
      ext z
      exact mem_algebraicClosure_iff
    rw [heq]
    exact Algebraic.countable ℚ ℝ
  exact hF

instance : SecondCountableTopology DF :=
  ContinuousMonoidHom.isClosedEmbedding_coe.isEmbedding.secondCountableTopology

/-- The averaged measure is carried by the characters continuous on the second axis. -/
theorem tauK_A2_compl : tauK μ hsh hMn A2ᶜ = 0 := by
  have h := meanMeasure_map_of_invariant hMn act13 continuous_act13
    ((spinMeasure μ hsh).restrict A12) continuous_res2 (fun u χ => res2_act13 u χ)
  have h1 : tauK μ hsh hMn A2ᶜ = (tauK μ hsh hMn).map res2 CFᶜ := by
    rw [Measure.map_apply continuous_res2.measurable measurableSet_CF.compl]
    rfl
  rw [h1, tauK, h, Measure.map_apply continuous_res2.measurable measurableSet_CF.compl,
    Measure.restrict_apply (measurableSet_CF.compl.preimage continuous_res2.measurable)]
  have he : res2 ⁻¹' CFᶜ ∩ A12 = ∅ := by
    ext χ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h2 h12
    exact h2 (A12_subset_A2 h12)
  rw [he, measure_empty]

theorem tauK_univ_le : tauK μ hsh hMn Set.univ ≤ 1 := by
  have h := meanMeasure_real_univ hMn act13 continuous_act13 ((spinMeasure μ hsh).restrict A12)
  have h2 : ((spinMeasure μ hsh).restrict A12).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have h3 := spinMeasure_real_univ μ hsh
    rw [measureReal_def] at h3
    rw [← h3]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h4 : (tauK μ hsh hMn).real Set.univ ≤ 1 := by
    rw [tauK, h]
    exact h2
  rw [measureReal_def] at h4
  have h5 := (ENNReal.ofReal_le_ofReal h4)
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at h5

theorem j3_mem_A13 (ξ : E3) : j3 ξ ∈ A13 := by
  refine ⟨Multiplicative.ofAdd (⟨ξ 0, ξ 2⟩ : ℂ), ?_⟩
  apply PontryaginDual.ext
  intro g
  change j ⟨ξ 0, ξ 2⟩ g = ev3 (mkPt (reF (Multiplicative.toAdd g)) 0 (imF (Multiplicative.toAdd g)))
    (j3 ξ)
  rw [j_apply, ev3_j3, inner_E3]
  congr 1
  simp [embed, Complex.inner]
  ring

include hrot in
/-- **Lemma 18 of Hoff, Hu and Liu.**  For a point with nonzero second coordinate which is not
on the second axis, the average of the pair correlation over the rotations of the plane
`(1,3)` is the Fourier transform of a measure on `ℝ³`. -/
theorem mean_corrK_eq
    (hMinv : ∀ g : K → ℝ, BddFun g → ∀ w : K, Mn (fun u => g (u * w)) = Mn g)
    (p : algPts) (hp1 : coordF p 1 ≠ 0) (hp : coordF p 0 ≠ 0 ∨ coordF p 2 ≠ 0) :
    (Mn fun u => corrK μ (rotPt13 u p)) =
      ∫ ξ, Real.cos ⟪ξ, (p : E3)⟫_ℝ ∂((tauK μ hsh hMn).comap j3) := by
  have hemb : MeasurableEmbedding j3 := continuous_j3.measurableEmbedding j3_injective
  -- the part off the characters continuous on the plane `(1,3)` does not contribute
  have h0 := integral_compl_eval_eq_zero (tauK μ hsh hMn) res13 act13
    continuous_res13.measurable
    (fun u => ⟨(continuous_act13 u).measurable, tauK_map_act13 μ hsh hMn hMinv u⟩) res13_act13
    (φ := fun χ => (ev3 (mkPt 0 (coordF p 1) 0) χ : ℂ)) (continuous_ev3_coe _).measurable
    (fun χ => (Circle.norm_coe _).le)
    (fun u χ => by rw [ev3_act13, rotPt13_axis2])
    (e := cplx (coordF p 0) (coordF p 2)) (cplx_ne_zero hp)
  have e1 : ∀ χ : D3, (ev3 (mkPt 0 (coordF p 1) 0) χ : ℂ) *
      (eval (cplx (coordF p 0) (coordF p 2)) (res13 χ) : ℂ) = (ev3 p χ : ℂ) := by
    intro χ
    rw [ev3_split13 p χ, Circle.coe_mul, mul_comm]
    rfl
  simp only [e1] at h0
  have h0' : ∫ χ in A13ᶜ, (ev3 p χ : ℂ) ∂(tauK μ hsh hMn) = 0 := h0
  have hre0 : ∫ χ in A13ᶜ, (ev3 p χ : ℂ).re ∂(tauK μ hsh hMn) = 0 := by
    have h2 := Complex.reCLM.integral_comp_comm
      ((integrable_ev3 (tauK μ hsh hMn) p).restrict (s := A13ᶜ))
    simp only [Complex.reCLM_apply] at h2
    rw [h2, h0', Complex.zero_re]
  have hint : Integrable (fun χ : D3 => (ev3 p χ : ℂ).re) (tauK μ hsh hMn) :=
    (Complex.continuous_re.comp (continuous_ev3_coe p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := integral_add_compl measurableSet_A13 hint
  rw [hre0, add_zero, integral_re_ev3_tauK μ hsh hrot hMn p hp1] at h1
  rw [← h1]
  -- pass to the continuous characters
  have hset : A13 =ᵐ[tauK μ hsh hMn] Set.range j3 := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun χ hχ => ?_) (tauK_A2_compl μ hsh hMn)
      exact fun h2 => hχ.2 (mem_range_j3 hχ.1 h2)
    · have he : Set.range j3 \ A13 = ∅ := by
        ext χ
        simp only [Set.mem_sdiff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and,
          not_not]
        rintro ⟨ξ, rfl⟩
        exact j3_mem_A13 ξ
      rw [he, measure_empty]
  rw [setIntegral_congr_set hset, ← hemb.map_comap, hemb.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change (ev3 p (j3 ξ) : ℂ).re = Real.cos ⟪ξ, (p : E3)⟫_ℝ
  rw [ev3_j3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

end

/-! ### Theorem 19 -/

/-- **Lemma 7 of the paper**: the rotation-averaging theorem of Hoff, Hu and Liu, for the
two-letter alphabet and the spin as the only observable. -/
theorem lemma7_proof : Lemma7 := by
  intro μ hμ hsh hrot N z β M hz0 hprem
  obtain ⟨Mn, hMn, hMinv⟩ := exists_invariant_mean_K
  -- the hypothesis for all isometries preserving `K³`, in terms of the pair correlation
  have hprem' : ∀ (R : E3 →ₗᵢ[ℝ] E3) (hR : ∀ x, IsAlgPt x → IsAlgPt (R x)),
      ∑ l, β l * corrK μ ⟨R (z l), hR _ (z l).2⟩ ≤ M := by
    intro R hR
    rcases det_linearIsometry R with hd | hd
    · exact hprem R hR hd
    · have hR' : ∀ x, IsAlgPt x →
          IsAlgPt (((LinearIsometryEquiv.neg ℝ (E := E3)).toLinearIsometry.comp R) x) := by
        intro x hx i
        change IsAlgebraic ℚ (-(R x i))
        exact (hR x hx i).neg
      have hd' : LinearMap.det
          ((LinearIsometryEquiv.neg ℝ (E := E3)).toLinearIsometry.comp R).toLinearMap = 1 := by
        have e : ((LinearIsometryEquiv.neg ℝ (E := E3)).toLinearIsometry.comp R).toLinearMap =
            (-1 : ℝ) • R.toLinearMap := by
          ext x
          simp
        rw [e, LinearMap.det_smul, hd, finrank_euclideanSpace_fin]
        norm_num
      have h := hprem _ hR' hd'
      refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) h
      congr 1
      have h2 := corrK_neg μ hsh ⟨R (z l), hR _ (z l).2⟩
      rw [← h2]
      rfl
  have hΛ1 : (tauK μ hsh hMn).comap j3 Set.univ ≤ 1 := by
    have hemb : MeasurableEmbedding j3 := continuous_j3.measurableEmbedding j3_injective
    rw [hemb.comap_apply]
    exact (measure_mono (Set.subset_univ _)).trans (tauK_univ_le μ hsh hMn)
  have hΛfin : IsFiniteMeasure ((tauK μ hsh hMn).comap j3) :=
    ⟨lt_of_le_of_lt hΛ1 ENNReal.one_lt_top⟩
  refine exists_spectral_of_algFrames hΛ1 (fun l => (z l : E3))
    (fun l h => hz0 l (Subtype.ext h)) β M ?_
  intro p hp h1 h2 h3 hadm
  -- the rotation with frame `p`
  have hR : ∀ x, IsAlgPt x → IsAlgPt ((frameIso p hp).toLinearIsometry x) :=
    fun x hx => isAlgPt_frameVec h1 h2 h3 hx
  -- the hypothesis for the rotation followed by a rotation of the plane `(1,3)`
  have hu : ∀ u : K, ∑ l, β l *
      corrK μ (rotPt13 u ⟨(frameIso p hp).toLinearIsometry (z l), hR _ (z l).2⟩) ≤ M := by
    intro u
    have ha : IsAlgebraic ℚ ((cosK u : F) : ℝ) := mem_algebraicClosure_iff.mp (cosK u).2
    have hb : IsAlgebraic ℚ ((sinK u : F) : ℝ) := mem_algebraicClosure_iff.mp (sinK u).2
    have h := hprem'
      ((rotYL (cosK u) (sinK u) (cosK_sq_add_sinK_sq u)).comp (frameIso p hp).toLinearIsometry)
      (fun x hx => isAlgPt_rotY ha hb (hR x hx))
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) h
    congr 2
  -- average over the rotations of the plane `(1,3)`
  have hb : ∀ l, BddFun fun u : K =>
      corrK μ (rotPt13 u ⟨(frameIso p hp).toLinearIsometry (z l), hR _ (z l).2⟩) :=
    fun l => ⟨1, fun u => abs_corrK_le μ _⟩
  have hmean : ∑ l, β l * Mn (fun u : K =>
      corrK μ (rotPt13 u ⟨(frameIso p hp).toLinearIsometry (z l), hR _ (z l).2⟩)) ≤ M := by
    have h4 := hMn.mono (BddFun.sum Finset.univ fun l _ => (hb l).const_mul (β l))
      (BddFun.const M) hu
    rw [hMn.const, hMn.sum Finset.univ fun l _ => (hb l).const_mul (β l)] at h4
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) h4
    exact (hMn.smul (β l) _ (hb l)).symm
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) hmean
  congr 1
  have h5 := mean_corrK_eq μ hsh hrot hMn hMinv
    ⟨(frameIso p hp).toLinearIsometry (z l), hR _ (z l).2⟩
    (fun h => (hadm l).2 (congrArg Subtype.val h))
    (Or.inl fun h => (hadm l).1 (congrArg Subtype.val h))
  rw [h5]
  rfl

end

end UnitSquare
