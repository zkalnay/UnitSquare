module

public import UnitSquare.CertificateCases
public import Mathlib.Tactic.IntervalCases

/-!
# The certificate of Theorem 3: `H_l` is positive definite for every degree `l`

This is Steps 5 and 6 of the proof of Theorem 3.  For `l ≤ 15` the statement is the explicit
table in `UnitSquare.CertificateCases`.  For `l ≥ 16` the energy bound gives `|P_l(z)| < 1/4`
at the four arguments `1/2, 0, 3/4, 1/√2`, hence `det H_l ≥ 8536303/16000000`.

Throughout, `s` is a real number with `s ^ 2 = 1/2`; the paper uses `s = 1/√2`.
-/

@[expose] public section

namespace UnitSquare

theorem abs_legHalf_lt {l : ℕ} (hl : 16 ≤ l) : |legendre (1 / 2) l| < 1 / 4 :=
  abs_legendre_lt_quarter (by norm_num) energy_legHalf hl

theorem abs_legZero_lt {l : ℕ} (hl : 16 ≤ l) : |legendre 0 l| < 1 / 4 :=
  abs_legendre_lt_quarter (by norm_num) energy_legZero hl

theorem abs_legTQ_lt {l : ℕ} (hl : 16 ≤ l) : |legendre (3 / 4) l| < 1 / 4 :=
  abs_legendre_lt_quarter (by norm_num) energy_legTQ hl

theorem abs_legS_lt {s : ℝ} (hs : s ^ 2 = 1 / 2) {l : ℕ} (hl : 16 ≤ l) :
    |legendre s l| < 1 / 4 :=
  abs_legendre_lt_quarter (by rw [hs]; norm_num) (energy_legS hs) hl

/-- Entrywise bounds on `H_l` for `l ≥ 16`:
`H11 > a - (c + h)/4`, `H22 > b - 3/4` and `H12 ^ 2 < (h/4)^2`. -/
theorem cert_tail {s : ℝ} (hs : s ^ 2 = 1 / 2) {l : ℕ} (hl : 16 ≤ l) :
    222725 / 100000 < H11 l ∧ 1222 / 1000 < H22 l ∧ H12 s l ^ 2 < (5917 / 4000) ^ 2 := by
  obtain ⟨h1l, h1u⟩ := abs_lt.mp (abs_legHalf_lt hl)
  obtain ⟨h2l, h2u⟩ := abs_lt.mp (abs_legZero_lt hl)
  obtain ⟨h3l, h3u⟩ := abs_lt.mp (abs_legTQ_lt hl)
  obtain ⟨h4l, h4u⟩ := abs_lt.mp (abs_legS_lt hs hl)
  refine ⟨by unfold H11; linarith, by unfold H22; linarith, ?_⟩
  unfold H12
  exact sq_lt_sq' (by linarith) (by linarith)

/-- Step 6: `det H_l > 8536303/16000000` for every `l ≥ 16`. -/
theorem det_tail {s : ℝ} (hs : s ^ 2 = 1 / 2) {l : ℕ} (hl : 16 ≤ l) :
    8536303 / 16000000 < H11 l * H22 l - H12 s l ^ 2 := by
  obtain ⟨hA, hB, hC⟩ := cert_tail hs hl
  have h1 : (222725 / 100000 : ℝ) * (1222 / 1000) < H11 l * H22 l :=
    mul_lt_mul'' hA hB (by norm_num) (by norm_num)
  have h2 : (222725 / 100000 : ℝ) * (1222 / 1000) - (5917 / 4000) ^ 2 = 8536303 / 16000000 := by
    norm_num
  linarith

/-- **The certificate (equation (3)).** For every degree `l ≥ 0` the symmetric matrix
`H_l = !![H11 l, H12 s l; H12 s l, H22 l]` is positive definite: its diagonal entries and its
determinant are positive. -/
theorem certificate {s : ℝ} (hs : s ^ 2 = 1 / 2) (l : ℕ) :
    0 < H11 l ∧ 0 < H22 l ∧ H12 s l ^ 2 < H11 l * H22 l := by
  rcases Nat.lt_or_ge l 16 with hl | hl
  · interval_cases l
    exacts [cert_0 hs, cert_1 hs, cert_2 hs, cert_3 hs, cert_4 hs, cert_5 hs, cert_6 hs,
      cert_7 hs, cert_8 hs, cert_9 hs, cert_10 hs, cert_11 hs, cert_12 hs, cert_13 hs,
      cert_14 hs, cert_15 hs]
  · obtain ⟨hA, hB, -⟩ := cert_tail hs hl
    have hd := det_tail hs hl
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A uniform lower bound for all the determinants: `det H_l > 4/1000` for every `l`.
(The minimum, `≈ 0.0048`, is attained at `l = 2`.) -/
theorem det_lower_bound {s : ℝ} (hs : s ^ 2 = 1 / 2) (l : ℕ) :
    4 / 1000 < H11 l * H22 l - H12 s l ^ 2 := by
  rcases Nat.lt_or_ge l 16 with hl | hl
  · interval_cases l
    · rw [det_0 hs]; norm_num
    · rw [det_1 hs]; norm_num
    · rw [det_2 hs]; norm_num
    · rw [det_3 hs]; norm_num
    · rw [det_4 hs]; norm_num
    · rw [det_5 hs]; norm_num
    · rw [det_6 hs]; norm_num
    · rw [det_7 hs]; norm_num
    · rw [det_8 hs]; norm_num
    · rw [det_9 hs]; norm_num
    · rw [det_10 hs]; norm_num
    · rw [det_11 hs]; norm_num
    · rw [det_12 hs]; norm_num
    · rw [det_13 hs]; norm_num
    · rw [det_14 hs]; norm_num
    · rw [det_15 hs]; norm_num
  · have hd := det_tail hs hl
    linarith

/-- `tr (H G) ≥ 0` when the symmetric 2×2 matrix `H = !![A, B; B, D]` is positive definite and
`G = !![x, y; y, w]` is positive semidefinite. -/
theorem trace_mul_nonneg {A B D x y w : ℝ} (hA : 0 < A) (hD : 0 < D) (hdet : B ^ 2 < A * D)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hG : y ^ 2 ≤ x * w) : 0 ≤ A * x + 2 * B * y + D * w := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · have hy : y = 0 := by
      have : y ^ 2 ≤ 0 := by simpa using hG
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg y))
    subst hy
    have := mul_nonneg hD.le hw
    linarith
  · have h1 : 0 ≤ A * (A * x ^ 2 + 2 * B * x * y + D * y ^ 2) := by
      nlinarith [sq_nonneg (A * x + B * y), mul_nonneg (sub_nonneg.mpr hdet.le) (sq_nonneg y)]
    have h2 : 0 ≤ A * x ^ 2 + 2 * B * x * y + D * y ^ 2 := nonneg_of_mul_nonneg_right h1 hA
    have h3 : 0 ≤ x * (A * x + 2 * B * y + D * w) := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hG)]
    exact nonneg_of_mul_nonneg_right h3 hx'

end UnitSquare
