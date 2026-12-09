module

public import UnitSquare.Legendre
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Harmonic polynomials in three variables: the zonal mean value property

For a homogeneous harmonic polynomial `H` of degree `m` in three variables and `z² + s² = 1`,

  `(1/2π) ∫₀^{2π} H(z, s cos θ, s sin θ) dθ = H(1, 0, 0) · P_m(z)`

(`circ_harmonic`), where `P_m` is the Legendre polynomial.  This is the algebraic heart of the
Funk–Hecke formula.

The proof avoids coefficients and zonal harmonics.  With `D = x₁ ∂₂ - x₂ ∂₁` the generator of
rotations about the first axis, the mean over the circle of `D F` vanishes for every polynomial
`F` (`circ_Dθ`, the fundamental theorem of calculus).  For harmonic homogeneous `H`, Euler's
identity turns `D² H` into an expression in `H`, `∂₀ H`, `∂₀² H` (`harmonic_key`), which gives
the three-term relation

  `m² ⟨H⟩ = (2m - 1) z ⟨∂₀ H⟩ - ⟨∂₀² H⟩`

(`circ_harmonic_step`) between the means of `H`, `∂₀ H`, `∂₀² H`.  Since `∂₀ H`, `∂₀² H` are
harmonic of degrees `m - 1`, `m - 2`, induction on `m` and Bonnet's recurrence finish the proof.
-/

@[expose] public section

open MvPolynomial
open scoped Real

namespace UnitSquare

/-- Polynomials in three variables. -/
abbrev Poly : Type := MvPolynomial (Fin 3) ℝ

/-! ### The Laplacian -/

/-- The Laplacian on polynomials in three variables. -/
noncomputable def lap : Poly →ₗ[ℝ] Poly :=
  (pderiv 0).toLinearMap ∘ₗ (pderiv 0).toLinearMap +
    (pderiv 1).toLinearMap ∘ₗ (pderiv 1).toLinearMap +
    (pderiv 2).toLinearMap ∘ₗ (pderiv 2).toLinearMap

theorem lap_apply (F : Poly) :
    lap F = pderiv 0 (pderiv 0 F) + pderiv 1 (pderiv 1 F) + pderiv 2 (pderiv 2 F) := rfl

theorem pderiv_X_mul_self (i : Fin 3) (F : Poly) :
    pderiv i (X i * F) = F + X i * pderiv i F := by
  rw [pderiv_mul, pderiv_X_self, one_mul]

theorem pderiv_X_mul_of_ne {i j : Fin 3} (h : j ≠ i) (F : Poly) :
    pderiv i (X j * F) = X j * pderiv i F := by
  rw [pderiv_mul, pderiv_X_of_ne h, zero_mul, zero_add]

theorem pderiv_pderiv_pderiv (i j : Fin 3) (F : Poly) :
    pderiv j (pderiv j (pderiv i F)) = pderiv i (pderiv j (pderiv j F)) := by
  rw [pderiv_comm j i F, pderiv_comm j i (pderiv j F)]

theorem lap_pderiv (i : Fin 3) (F : Poly) : lap (pderiv i F) = pderiv i (lap F) := by
  simp only [lap_apply, map_add, pderiv_pderiv_pderiv]

/-- Euler's identity for homogeneous polynomials in three variables. -/
theorem euler {H : Poly} {m : ℕ} (hH : H.IsHomogeneous m) :
    X 0 * pderiv 0 H + X 1 * pderiv 1 H + X 2 * pderiv 2 H = C (m : ℝ) * H := by
  have h := hH.sum_X_mul_pderiv
  rw [Fin.sum_univ_three] at h
  rw [h, nsmul_eq_mul, map_natCast]

/-- At the pole `(1, 0, 0)`, `∂₀ H = m H` for `H` homogeneous of degree `m`. -/
theorem eval_pole_pderiv {H : Poly} {m : ℕ} (hH : H.IsHomogeneous m) :
    eval ![1, 0, 0] (pderiv 0 H) = m * eval ![1, 0, 0] H := by
  have h := congrArg (eval ![1, 0, 0]) (euler hH)
  simpa using h

/-! ### Means over circles of latitude -/

/-- The point at angle `θ` of the circle `{(z, s cos θ, s sin θ)}`. -/
noncomputable def circPt (z s θ : ℝ) : Fin 3 → ℝ := ![z, s * Real.cos θ, s * Real.sin θ]

theorem continuous_circPt (z s : ℝ) : Continuous (circPt z s) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [circPt] <;> fun_prop

theorem continuous_eval_circPt (z s : ℝ) (F : Poly) :
    Continuous fun θ => eval (circPt z s θ) F :=
  (MvPolynomial.continuous_eval F).comp (continuous_circPt z s)

/-- The mean of a polynomial over the circle `{(z, s cos θ, s sin θ)}`. -/
noncomputable def circ (z s : ℝ) : Poly →ₗ[ℝ] ℝ where
  toFun F := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, eval (circPt z s θ) F
  map_add' F G := by
    have hF : IntervalIntegrable (fun θ => eval (circPt z s θ) F) MeasureTheory.volume 0
        (2 * π) := (continuous_eval_circPt z s F).intervalIntegrable 0 (2 * π)
    have hG : IntervalIntegrable (fun θ => eval (circPt z s θ) G) MeasureTheory.volume 0
        (2 * π) := (continuous_eval_circPt z s G).intervalIntegrable 0 (2 * π)
    simp only [map_add]
    rw [intervalIntegral.integral_add hF hG, mul_add]
  map_smul' c F := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]; ring

theorem circ_apply (z s : ℝ) (F : Poly) :
    circ z s F = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, eval (circPt z s θ) F := rfl

theorem circ_C (z s c : ℝ) : circ z s (C c) = c := by
  rw [circ_apply]
  simp only [eval_C, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem circ_C_mul (z s c : ℝ) (F : Poly) : circ z s (C c * F) = c * circ z s F := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem circ_X0_mul (z s : ℝ) (F : Poly) : circ z s (X 0 * F) = z * circ z s F := by
  have h : ∀ θ, circPt z s θ 0 = z := fun θ => rfl
  simp only [circ_apply, map_mul, eval_X, h]
  rw [intervalIntegral.integral_const_mul]; ring

theorem circ_rho_mul (z s : ℝ) (F : Poly) :
    circ z s ((X 1 ^ 2 + X 2 ^ 2) * F) = s ^ 2 * circ z s F := by
  have h : ∀ θ, circPt z s θ 1 ^ 2 + circPt z s θ 2 ^ 2 = s ^ 2 := fun θ => by
    show (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ
  simp only [circ_apply, map_mul, map_add, map_pow, eval_X, h]
  rw [intervalIntegral.integral_const_mul]; ring

/-- The chain rule for a polynomial along a curve. -/
theorem hasDerivAt_eval_curve {γ : ℝ → Fin 3 → ℝ} {γ' : Fin 3 → ℝ} {t : ℝ}
    (hγ : ∀ i, HasDerivAt (fun t => γ t i) (γ' i) t) (F : Poly) :
    HasDerivAt (fun t => eval (γ t) F)
      (γ' 0 * eval (γ t) (pderiv 0 F) + γ' 1 * eval (γ t) (pderiv 1 F) +
        γ' 2 * eval (γ t) (pderiv 2 F)) t := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    ring
  | mul_X p k hp =>
    have h := hp.mul (hγ k)
    simp only [map_mul, eval_X]
    convert h using 1
    fin_cases k <;> simp [pderiv_X] <;> ring

/-- The generator of the rotations about the first axis. -/
noncomputable def Dθ (F : Poly) : Poly := X 1 * pderiv 2 F - X 2 * pderiv 1 F

/-- The mean over a circle of latitude of an angular derivative vanishes. -/
theorem circ_Dθ (z s : ℝ) (F : Poly) : circ z s (Dθ F) = 0 := by
  have hγ : ∀ θ : ℝ, ∀ i, HasDerivAt (fun t => circPt z s t i)
      ((![0, -(s * Real.sin θ), s * Real.cos θ] : Fin 3 → ℝ) i) θ := by
    intro θ i
    fin_cases i
    · exact hasDerivAt_const θ z
    · simpa [circPt] using (Real.hasDerivAt_cos θ).const_mul s
    · simpa [circPt] using (Real.hasDerivAt_sin θ).const_mul s
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => eval (circPt z s t) F)
      (eval (circPt z s θ) (Dθ F)) θ := by
    intro θ _
    convert hasDerivAt_eval_curve (hγ θ) F using 1
    have h1 : circPt z s θ 1 = s * Real.cos θ := rfl
    have h2 : circPt z s θ 2 = s * Real.sin θ := rfl
    simp only [Dθ, map_sub, map_mul, eval_X, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hint : IntervalIntegrable (fun θ => eval (circPt z s θ) (Dθ F)) MeasureTheory.volume 0
      (2 * π) := (continuous_eval_circPt z s (Dθ F)).intervalIntegrable 0 (2 * π)
  have hper : circPt z s (2 * π) = circPt z s 0 := by simp [circPt]
  rw [circ_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hper, sub_self, mul_zero]

/-! ### The key identity -/

theorem Dθ_Dθ (F : Poly) : Dθ (Dθ F) =
    X 1 ^ 2 * pderiv 2 (pderiv 2 F) + X 2 ^ 2 * pderiv 1 (pderiv 1 F)
      - 2 * (X 1 * X 2) * pderiv 1 (pderiv 2 F) - X 1 * pderiv 1 F - X 2 * pderiv 2 F := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Dθ, map_sub, pderiv_X_mul_self, pderiv_X_mul_of_ne h12, pderiv_X_mul_of_ne h21]
  rw [pderiv_comm 2 1 F]
  ring

/-- For a harmonic polynomial satisfying Euler's identity with degree `c`, the second angular
derivative `D² H` is an explicit combination of `H`, `∂₀ H` and `∂₀² H`. -/
theorem harmonic_key {H : Poly} {c : ℝ}
    (hE : X 0 * pderiv 0 H + X 1 * pderiv 1 H + X 2 * pderiv 2 H = C c * H) (hL : lap H = 0) :
    Dθ (Dθ H) + C c * (C c * H) - C (2 * c - 1) * (X 0 * pderiv 0 H)
      + X 0 * (X 0 * pderiv 0 (pderiv 0 H)) + (X 1 ^ 2 + X 2 ^ 2) * pderiv 0 (pderiv 0 H) = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have e0 := congrArg (pderiv 0) hE
  have e1 := congrArg (pderiv 1) hE
  have e2 := congrArg (pderiv 2) hE
  simp only [map_add, pderiv_X_mul_self, pderiv_X_mul_of_ne h10, pderiv_X_mul_of_ne h20,
    pderiv_X_mul_of_ne h01, pderiv_X_mul_of_ne h21, pderiv_X_mul_of_ne h02,
    pderiv_X_mul_of_ne h12, pderiv_C_mul] at e0 e1 e2
  rw [pderiv_comm 1 0 H] at e1
  rw [pderiv_comm 2 0 H, pderiv_comm 2 1 H] at e2
  rw [lap_apply] at hL
  have hC : (C (2 * c - 1) : Poly) = 2 * C c - 1 := by
    rw [map_sub, map_mul, map_one]
    congr 2
  rw [Dθ_Dθ, hC]
  linear_combination (X 1 ^ 2 + X 2 ^ 2) * hL - X 1 * e1 - X 2 * e2 - C c * hE + X 0 * e0

/-- The three-term relation between the circle means of `H`, `∂₀ H`, `∂₀² H`. -/
theorem circ_harmonic_step {z s c : ℝ} (hzs : z ^ 2 + s ^ 2 = 1) {H : Poly}
    (hE : X 0 * pderiv 0 H + X 1 * pderiv 1 H + X 2 * pderiv 2 H = C c * H) (hL : lap H = 0) :
    c ^ 2 * circ z s H =
      (2 * c - 1) * z * circ z s (pderiv 0 H) - circ z s (pderiv 0 (pderiv 0 H)) := by
  have h := congrArg (circ z s) (harmonic_key hE hL)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * c - 1 := ⟨_, rfl⟩
  rw [← hd] at h
  simp only [map_add, map_sub, map_zero, circ_Dθ, circ_C_mul, circ_X0_mul, circ_rho_mul] at h
  rw [hd] at h
  linear_combination h - circ z s (pderiv 0 (pderiv 0 H)) * hzs

/-- **The zonal mean value property.**  The mean of a homogeneous harmonic polynomial of
degree `m` over the circle of latitude `z` of the unit sphere is its value at the pole times
the Legendre polynomial `P_m(z)`. -/
theorem circ_harmonic {z s : ℝ} (hzs : z ^ 2 + s ^ 2 = 1) (m : ℕ) :
    ∀ H : Poly, H.IsHomogeneous m → lap H = 0 →
      circ z s H = eval ![1, 0, 0] H * legendre z m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro H hH hL
    have hH1 : (pderiv 0 H).IsHomogeneous (m - 1) := hH.pderiv
    have hH2 : (pderiv 0 (pderiv 0 H)).IsHomogeneous (m - 1 - 1) := hH1.pderiv
    have hL1 : lap (pderiv 0 H) = 0 := by rw [lap_pderiv, hL, map_zero]
    have hL2 : lap (pderiv 0 (pderiv 0 H)) = 0 := by rw [lap_pderiv, hL1, map_zero]
    have p1 := eval_pole_pderiv hH
    have p2 := eval_pole_pderiv hH1
    have hstep := circ_harmonic_step hzs (euler hH) hL
    rcases m with _ | _ | m
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hH
      rw [hH, circ_C, eval_C, legendre_zero, mul_one]
    · have i1 := ih 0 (by norm_num) _ hH1 hL1
      have i2 := ih 0 (by norm_num) _ hH2 hL2
      rw [i1, i2, p2, p1, legendre_zero] at hstep
      rw [legendre_one]
      push_cast at hstep
      linear_combination hstep
    · have i1 := ih (m + 1) (by omega) _ hH1 hL1
      have i2 := ih m (by omega) _ hH2 hL2
      rw [i1, i2, p2, p1] at hstep
      have hb : ((m : ℝ) + 2) * legendre z (m + 1 + 1) =
          (2 * (m : ℝ) + 3) * z * legendre z (m + 1) - ((m : ℝ) + 1) * legendre z m := bonnet z m
      push_cast at hstep
      have hm : ((m : ℝ) + 1 + 1) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm
      linear_combination hstep - ((m : ℝ) + 1 + 1) * eval ![1, 0, 0] H * hb

end UnitSquare
