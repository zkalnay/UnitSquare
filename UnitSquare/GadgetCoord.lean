module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Lemma 11 in coordinates: four unit squares from a small rectangle

We work in coordinates `(x, y, z)` with respect to an orthonormal frame `(A, B, n)`: `A`, `B`
are the sides of the target square `Q` and `n` is its normal.

A small rectangle in the plane spanned by `B` and `n` is described by a unit vector
`H = (0, H₂, H₃)`, a length `N` and a signed length `κ`: its sides are
`h = N H = (0, N H₂, N H₃)` and `k = κ (0, H₃, -H₂)`.

For `α² = 1 - κ²/4`, `β² = 1 - N²/4` and signs `σ, τ = ±1` put

* `a_σ     = (α, σ κ H₃ / 2, -σ κ H₂ / 2)`                       (`sideA`),
* `b_{σ,τ} = β (H × a_σ) + τ h / 2`
           `= (-β σ κ / 2, β α H₃ + τ N H₂ / 2, -β α H₂ + τ N H₃ / 2)`   (`sideB`).

Then `a_σ`, `b_{σ,τ}` are orthonormal, `a₊ - a₋ = k` and `b_{σ,+} - b_{σ,-} = h`.
This is Step 1 of the proof of Lemma 11 (with `b₀ = H × a`).
-/

@[expose] public section

namespace UnitSquare

/-- Coordinates with respect to an orthonormal frame `(A, B, n)`. -/
abbrev Coord : Type := Fin 3 → ℝ

/-- The dot product in coordinates. -/
def dot (v w : Coord) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

@[simp] theorem dot_vec (a b c d e f : ℝ) :
    dot ![a, b, c] ![d, e, f] = a * d + b * e + c * f := by
  simp [dot]

theorem dot_comm (v w : Coord) : dot v w = dot w v := by
  simp only [dot]; ring

theorem dot_add_left (u v w : Coord) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply]; ring

theorem dot_sub_left (u v w : Coord) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply]; ring

theorem dot_add_right (u v w : Coord) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply]; ring

theorem dot_sub_right (u v w : Coord) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply]; ring

theorem dot_self_nonneg (v : Coord) : 0 ≤ dot v v := by
  simp only [dot]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

theorem dot_self_eq_zero {v : Coord} (h : dot v v = 0) : v = 0 := by
  simp only [dot] at h
  have h0 : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  ext i; fin_cases i <;> simpa

/-- The squared distance of a unit vector from the `i`-th basis vector. -/
theorem dot_sub_single (w : Coord) (hw : dot w w = 1) (i : Fin 3) :
    dot (w - Pi.single i 1) (w - Pi.single i 1) = 2 - 2 * w i := by
  fin_cases i <;> simp [dot] at hw ⊢ <;> linarith

/-! ### The sides of the four unit squares -/

/-- The near-normal side `h = N (0, H₂, H₃)` of the small rectangle. -/
def rectH (N H₂ H₃ : ℝ) : Coord := ![0, N * H₂, N * H₃]

/-- The other side `k = κ (0, H₃, -H₂)` of the small rectangle. -/
def rectK (κ H₂ H₃ : ℝ) : Coord := ![0, κ * H₃, -(κ * H₂)]

/-- The first side `a_σ = α A + σ k / 2` of the unit squares. -/
noncomputable def sideA (α κ H₂ H₃ σ : ℝ) : Coord := ![α, σ * κ * H₃ / 2, -(σ * κ * H₂) / 2]

/-- The second side `b_{σ,τ} = β (H × a_σ) + τ h / 2` of the unit squares. -/
noncomputable def sideB (α β N κ H₂ H₃ σ τ : ℝ) : Coord :=
  ![-(β * σ * κ) / 2, β * α * H₃ + τ * N * H₂ / 2, -(β * α * H₂) + τ * N * H₃ / 2]

section Sides

variable {α β N κ H₂ H₃ σ τ : ℝ}

theorem dot_rectH_rectK : dot (rectH N H₂ H₃) (rectK κ H₂ H₃) = 0 := by
  unfold rectH rectK; rw [dot_vec]; ring

theorem dot_sideA_self (hα : α ^ 2 = 1 - κ ^ 2 / 4) (hH : H₂ ^ 2 + H₃ ^ 2 = 1)
    (hσ : σ = 1 ∨ σ = -1) : dot (sideA α κ H₂ H₃ σ) (sideA α κ H₂ H₃ σ) = 1 := by
  unfold sideA; rw [dot_vec]
  rcases hσ with rfl | rfl <;> linear_combination hα + (κ ^ 2 / 4) * hH

theorem dot_sideB_self (hα : α ^ 2 = 1 - κ ^ 2 / 4) (hβ : β ^ 2 = 1 - N ^ 2 / 4)
    (hH : H₂ ^ 2 + H₃ ^ 2 = 1) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    dot (sideB α β N κ H₂ H₃ σ τ) (sideB α β N κ H₂ H₃ σ τ) = 1 := by
  unfold sideB; rw [dot_vec]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    linear_combination (β ^ 2) * hα + hβ + (β ^ 2 * α ^ 2 + N ^ 2 / 4) * hH

theorem dot_sideA_sideB (hH : H₂ ^ 2 + H₃ ^ 2 = 1) :
    dot (sideA α κ H₂ H₃ σ) (sideB α β N κ H₂ H₃ σ τ) = 0 := by
  unfold sideA sideB; rw [dot_vec]
  linear_combination (σ * κ * β * α / 2) * hH

/-- `a₊ = k + a₋`. -/
theorem sideA_one : sideA α κ H₂ H₃ 1 = rectK κ H₂ H₃ + sideA α κ H₂ H₃ (-1) := by
  ext i; fin_cases i <;> simp [sideA, rectK] <;> ring

/-- `b_{σ,+} = h + b_{σ,-}`. -/
theorem sideB_one :
    sideB α β N κ H₂ H₃ σ 1 = rectH N H₂ H₃ + sideB α β N κ H₂ H₃ σ (-1) := by
  ext i; fin_cases i <;> simp [sideB, rectH] <;> ring

/-! ### Estimates -/

/-- `1 - x ≤ y` for the nonnegative root `y` of `y² = 1 - x`, `0 ≤ x`. -/
theorem one_sub_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 = 1 - x) (hx : 0 ≤ x) : 1 - x ≤ y := by
  have hy1 : y ≤ 1 := by nlinarith
  nlinarith

theorem sideA_zero : sideA α κ H₂ H₃ σ 0 = α := by simp [sideA]

theorem sideA_one_coord : sideA α κ H₂ H₃ σ 1 = σ * κ * H₃ / 2 := by simp [sideA]

theorem sideB_one_coord :
    sideB α β N κ H₂ H₃ σ τ 1 = β * α * H₃ + τ * N * H₂ / 2 := by simp [sideB]

/-- The `B`-coordinate of `b_{σ,τ}` is close to `1` when `N`, `κ` and `H₂` are small:
`b₂ ≥ 1 - 2 μ²` if `N, |κ|, |H₂| ≤ μ ≤ 1` and `H₃ ≥ 0`. -/
theorem sideB_one_coord_ge {μ : ℝ} (hα0 : 0 ≤ α) (hα : α ^ 2 = 1 - κ ^ 2 / 4) (hβ0 : 0 ≤ β)
    (hβ : β ^ 2 = 1 - N ^ 2 / 4) (hH : H₂ ^ 2 + H₃ ^ 2 = 1) (hH₃ : 0 ≤ H₃)
    (hτ : τ = 1 ∨ τ = -1) (hμ1 : μ ≤ 1) (hN0 : 0 ≤ N) (hN : N ≤ μ) (hκ : |κ| ≤ μ)
    (hH₂ : |H₂| ≤ μ) : 1 - 2 * μ ^ 2 ≤ sideB α β N κ H₂ H₃ σ τ 1 := by
  rw [sideB_one_coord]
  have hμ0 : 0 ≤ μ := le_trans hN0 hN
  have hκ2 : κ ^ 2 ≤ μ ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hκ) (le_of_abs_le hκ); simpa using this
  have hH2 : H₂ ^ 2 ≤ μ ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hH₂) (le_of_abs_le hH₂); simpa using this
  have hN2 : N ^ 2 ≤ μ ^ 2 := by nlinarith
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hα' : 1 - μ ^ 2 / 4 ≤ α := by
    have := one_sub_le_of_sq hα0 hα (by positivity); linarith
  have hβ' : 1 - μ ^ 2 / 4 ≤ β := by
    have := one_sub_le_of_sq hβ0 hβ (by positivity); linarith
  have hH' : 1 - μ ^ 2 ≤ H₃ := by
    have := one_sub_le_of_sq hH₃ (by linarith : H₃ ^ 2 = 1 - H₂ ^ 2) (by positivity); linarith
  have hα1 : α ≤ 1 := by nlinarith [sq_nonneg κ]
  have hβ1 : β ≤ 1 := by nlinarith [sq_nonneg N]
  have hH1 : H₃ ≤ 1 := by nlinarith [sq_nonneg H₂]
  -- the product of the three factors
  have hprod : 1 - μ ^ 2 / 4 - μ ^ 2 / 4 - μ ^ 2 ≤ β * α * H₃ := by
    have h1 : (1 - μ ^ 2 / 4) * (1 - μ ^ 2 / 4) ≤ β * α :=
      mul_le_mul hβ' hα' (by linarith) hβ0
    have h2 : (1 - μ ^ 2 / 4) * (1 - μ ^ 2 / 4) * (1 - μ ^ 2) ≤ β * α * H₃ :=
      mul_le_mul h1 hH' (by linarith) (mul_nonneg hβ0 hα0)
    nlinarith [sq_nonneg μ, sq_nonneg (μ ^ 2)]
  -- the cross term
  have hcross : -(μ ^ 2 / 2) ≤ τ * N * H₂ / 2 := by
    have hNH : |N * H₂| ≤ μ * μ := by
      rw [abs_mul, abs_of_nonneg hN0]; exact mul_le_mul hN hH₂ (abs_nonneg _) hμ0
    obtain ⟨hl, hu⟩ := abs_le.mp hNH
    rcases hτ with rfl | rfl <;> nlinarith
  linarith

end Sides

/-! ### Rotations about the `A`-axis -/

/-- The linear map `(x, y, z) ↦ (x, C y - S z, S y + C z)`; a rotation about the first axis
when `C² + S² = 1`. -/
def rot (C S : ℝ) (w : Coord) : Coord := ![w 0, C * w 1 - S * w 2, S * w 1 + C * w 2]

@[simp] theorem rot_apply_zero (C S : ℝ) (w : Coord) : rot C S w 0 = w 0 := by simp [rot]

@[simp] theorem rot_apply_one (C S : ℝ) (w : Coord) : rot C S w 1 = C * w 1 - S * w 2 := by
  simp [rot]

@[simp] theorem rot_apply_two (C S : ℝ) (w : Coord) : rot C S w 2 = S * w 1 + C * w 2 := by
  simp [rot]

theorem dot_rot {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (v w : Coord) :
    dot (rot C S v) (rot C S w) = dot v w := by
  simp only [dot, rot_apply_zero, rot_apply_one, rot_apply_two]
  linear_combination (v 1 * w 1 + v 2 * w 2) * h

theorem rot_add (C S : ℝ) (v w : Coord) : rot C S (v + w) = rot C S v + rot C S w := by
  ext i; fin_cases i <;> simp [rot] <;> ring

theorem rot_sub (C S : ℝ) (v w : Coord) : rot C S (v - w) = rot C S v - rot C S w := by
  ext i; fin_cases i <;> simp [rot] <;> ring

@[simp] theorem rot_zero (C S : ℝ) : rot C S 0 = 0 := by
  ext i; fin_cases i <;> simp [rot]

/-- A vector off the axis determines the rotation. -/
theorem rot_param_injective {C S C' S' : ℝ} {w : Coord} (hw : w 1 ≠ 0 ∨ w 2 ≠ 0)
    (h : rot C S w = rot C' S' w) : C = C' ∧ S = S' := by
  have h1 : C * w 1 - S * w 2 = C' * w 1 - S' * w 2 := by
    have := congrFun h 1; simpa using this
  have h2 : S * w 1 + C * w 2 = S' * w 1 + C' * w 2 := by
    have := congrFun h 2; simpa using this
  have hpos : 0 < w 1 ^ 2 + w 2 ^ 2 := by
    rcases hw with hw | hw
    · have := sq_pos_of_ne_zero hw; nlinarith [sq_nonneg (w 2)]
    · have := sq_pos_of_ne_zero hw; nlinarith [sq_nonneg (w 1)]
  have hC : (C - C') * (w 1 ^ 2 + w 2 ^ 2) = 0 := by
    linear_combination (w 1) * h1 + (w 2) * h2
  have hS : (S - S') * (w 1 ^ 2 + w 2 ^ 2) = 0 := by
    linear_combination (w 1) * h2 - (w 2) * h1
  constructor
  · rcases mul_eq_zero.mp hC with h0 | h0
    · linarith
    · linarith
  · rcases mul_eq_zero.mp hS with h0 | h0
    · linarith
    · linarith

/-! ### A small rectangle and its four unit squares -/

/-- A rectangle in the `(B, n)`-plane with base point `x₀` and sides `h = N (0, H₂, H₃)`,
`k = κ (0, H₃, -H₂)`. -/
structure Rect where
  x₀ : Coord
  N : ℝ
  κ : ℝ
  H₂ : ℝ
  H₃ : ℝ

/-- The sign `±1` attached to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

namespace Rect

variable (R : Rect)

/-- `α = √(1 - κ²/4)`. -/
noncomputable def α : ℝ := √(1 - R.κ ^ 2 / 4)

/-- `β = √(1 - N²/4)`. -/
noncomputable def β : ℝ := √(1 - R.N ^ 2 / 4)

/-- The near-normal side of the rectangle. -/
def h : Coord := rectH R.N R.H₂ R.H₃

/-- The other side of the rectangle. -/
def k : Coord := rectK R.κ R.H₂ R.H₃

/-- Base points of the four unit squares: `x₀`, `x₀ + h`, `x₀ + k`, `x₀ + k + h`. -/
def base (σ τ : Bool) : Coord := R.x₀ + (if σ then 0 else R.k) + (if τ then 0 else R.h)

/-- First sides `a_σ` of the four unit squares. -/
noncomputable def u (σ : Bool) : Coord := sideA R.α R.κ R.H₂ R.H₃ (sgn σ)

/-- Second sides `b_{σ,τ}` of the four unit squares. -/
noncomputable def v (σ τ : Bool) : Coord :=
  sideB R.α R.β R.N R.κ R.H₂ R.H₃ (sgn σ) (sgn τ)

/-- The rectangle is small: `H` is a unit vector with `H₃ ≥ 0` and `N, |κ|, |H₂| ≤ μ ≤ 1`. -/
structure Small (μ : ℝ) : Prop where
  hH : R.H₂ ^ 2 + R.H₃ ^ 2 = 1
  hH₃ : 0 ≤ R.H₃
  hN0 : 0 ≤ R.N
  hN : R.N ≤ μ
  hκ : |R.κ| ≤ μ
  hH₂ : |R.H₂| ≤ μ
  hμ : μ ≤ 1

variable {R} {μ : ℝ}

theorem Small.mu_nonneg (hR : R.Small μ) : 0 ≤ μ := le_trans hR.hN0 hR.hN

theorem Small.kappa_sq_le (hR : R.Small μ) : R.κ ^ 2 ≤ μ ^ 2 := by
  have := sq_le_sq' (neg_le_of_abs_le hR.hκ) (le_of_abs_le hR.hκ); simpa using this

theorem Small.N_sq_le (hR : R.Small μ) : R.N ^ 2 ≤ μ ^ 2 := by
  have := hR.hN0; have := hR.hN; nlinarith

theorem Small.mu_sq_le_one (hR : R.Small μ) : μ ^ 2 ≤ 1 := by
  have := hR.mu_nonneg; have := hR.hμ; nlinarith

theorem Small.alpha_sq (hR : R.Small μ) : R.α ^ 2 = 1 - R.κ ^ 2 / 4 := by
  have := hR.kappa_sq_le; have := hR.mu_sq_le_one
  exact Real.sq_sqrt (by linarith)

theorem Small.beta_sq (hR : R.Small μ) : R.β ^ 2 = 1 - R.N ^ 2 / 4 := by
  have := hR.N_sq_le; have := hR.mu_sq_le_one
  exact Real.sq_sqrt (by linarith)

theorem alpha_nonneg : 0 ≤ R.α := Real.sqrt_nonneg _

theorem beta_nonneg : 0 ≤ R.β := Real.sqrt_nonneg _

/-- The four quadrilaterals are unit squares. -/
theorem Small.unit (hR : R.Small μ) (σ τ : Bool) :
    dot (R.u σ) (R.u σ) = 1 ∧ dot (R.v σ τ) (R.v σ τ) = 1 ∧ dot (R.u σ) (R.v σ τ) = 0 :=
  ⟨dot_sideA_self hR.alpha_sq hR.hH (sgn_cases σ),
    dot_sideB_self hR.alpha_sq hR.beta_sq hR.hH (sgn_cases σ) (sgn_cases τ),
    dot_sideA_sideB hR.hH⟩

theorem u_true : R.u true = R.k + R.u false := by
  simp only [u, k, sgn]; exact sideA_one

theorem v_true (σ : Bool) : R.v σ true = R.h + R.v σ false := by
  simp only [v, h, sgn]; exact sideB_one

theorem dot_h_self (hH : R.H₂ ^ 2 + R.H₃ ^ 2 = 1) : dot R.h R.h = R.N ^ 2 := by
  simp only [h, rectH, dot_vec]; linear_combination (R.N ^ 2) * hH

theorem dot_k_self (hH : R.H₂ ^ 2 + R.H₃ ^ 2 = 1) : dot R.k R.k = R.κ ^ 2 := by
  simp only [k, rectK, dot_vec]; linear_combination (R.κ ^ 2) * hH

/-- The `A`-coordinate of `a_σ` is `α ≥ 1 - μ²/4`. -/
theorem Small.u_zero_ge (hR : R.Small μ) (σ : Bool) : 1 - μ ^ 2 / 4 ≤ R.u σ 0 := by
  rw [u, sideA_zero]
  have := one_sub_le_of_sq alpha_nonneg hR.alpha_sq (by positivity)
  have := hR.kappa_sq_le
  linarith

/-- The `B`-coordinate of `a_σ` is at most `μ/2` in absolute value. -/
theorem Small.abs_u_one_le (hR : R.Small μ) (σ : Bool) : |R.u σ 1| ≤ μ / 2 := by
  rw [u, sideA_one_coord]
  have hH3 : |R.H₃| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [hR.hH, sq_nonneg R.H₂]
  have hs : |sgn σ| = 1 := by rcases sgn_cases σ with h | h <;> rw [h] <;> simp
  rw [abs_div, abs_mul, abs_mul, hs, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have : |R.κ| * |R.H₃| ≤ μ * 1 := mul_le_mul hR.hκ hH3 (abs_nonneg _) hR.mu_nonneg
  linarith

/-- The `B`-coordinate of `b_{σ,τ}` is at least `1 - 2μ²`. -/
theorem Small.v_one_ge (hR : R.Small μ) (σ τ : Bool) : 1 - 2 * μ ^ 2 ≤ R.v σ τ 1 :=
  sideB_one_coord_ge alpha_nonneg hR.alpha_sq beta_nonneg hR.beta_sq hR.hH hR.hH₃ (sgn_cases τ)
    hR.hμ hR.hN0 hR.hN hR.hκ hR.hH₂

/-- `|u + v + w|² ≤ 3 (|u|² + |v|² + |w|²)`. -/
theorem dot_add_three_le (u v w : Coord) :
    dot (u + v + w) (u + v + w) ≤ 3 * (dot u u + dot v v + dot w w) := by
  simp only [dot, Pi.add_apply]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 0 - w 0), sq_nonneg (v 0 - w 0),
    sq_nonneg (u 1 - v 1), sq_nonneg (u 1 - w 1), sq_nonneg (v 1 - w 1),
    sq_nonneg (u 2 - v 2), sq_nonneg (u 2 - w 2), sq_nonneg (v 2 - w 2)]

/-- The base points stay close to the origin. -/
theorem Small.dot_base_le (hR : R.Small μ) (σ τ : Bool) :
    dot (R.base σ τ) (R.base σ τ) ≤ 3 * (dot R.x₀ R.x₀ + 2 * μ ^ 2) := by
  have hk : dot (if σ then 0 else R.k) (if σ then 0 else R.k) ≤ μ ^ 2 := by
    cases σ
    · simp only [Bool.false_eq_true, ite_false]; rw [dot_k_self hR.hH]; exact hR.kappa_sq_le
    · simp only [ite_true]; simp [dot]; positivity
  have hh : dot (if τ then 0 else R.h) (if τ then 0 else R.h) ≤ μ ^ 2 := by
    cases τ
    · simp only [Bool.false_eq_true, ite_false]; rw [dot_h_self hR.hH]; exact hR.N_sq_le
    · simp only [ite_true]; simp [dot]; positivity
  have := dot_add_three_le R.x₀ (if σ then 0 else R.k) (if τ then 0 else R.h)
  unfold base
  linarith

end Rect

end UnitSquare
