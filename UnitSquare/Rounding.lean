module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The algebra of Step 6 in the proof of Theorem 12

`F 0, …, F 3` are the values of the continuous part `F` of the spin law at the four corners of
a fixed unit square.  Step 5 of the proof gives, for every corner `p`,

  `-(∑_{i<j} F i * F j) ≥ (1 - F p ^ 2) / 12`.

Step 6 deduces that the four values take both strict signs, so that the colouring by the sign
of `F` is not monochromatic on that square.
-/

@[expose] public section

namespace UnitSquare

/-- The sum of the six pair products of four reals. -/
def pairSum (F : Fin 4 → ℝ) : ℝ :=
  F 0 * F 1 + F 0 * F 2 + F 0 * F 3 + F 1 * F 2 + F 1 * F 3 + F 2 * F 3

theorem pairSum_neg (F : Fin 4 → ℝ) : pairSum (fun i => -F i) = pairSum F := by
  simp only [pairSum]; ring

private theorem exists_pos_of_parity {F : Fin 4 → ℝ} (hF : ∀ i, |F i| ≤ 1)
    (h : ∀ p, (1 - F p ^ 2) / 12 ≤ -pairSum F) : ∃ i, 0 < F i := by
  by_contra hex
  have hcon : ∀ i, F i ≤ 0 := fun i => not_lt.mp fun hi => hex ⟨i, hi⟩
  have hS : 0 ≤ pairSum F := by
    have h01 := mul_nonneg (neg_nonneg.mpr (hcon 0)) (neg_nonneg.mpr (hcon 1))
    have h02 := mul_nonneg (neg_nonneg.mpr (hcon 0)) (neg_nonneg.mpr (hcon 2))
    have h03 := mul_nonneg (neg_nonneg.mpr (hcon 0)) (neg_nonneg.mpr (hcon 3))
    have h12 := mul_nonneg (neg_nonneg.mpr (hcon 1)) (neg_nonneg.mpr (hcon 2))
    have h13 := mul_nonneg (neg_nonneg.mpr (hcon 1)) (neg_nonneg.mpr (hcon 3))
    have h23 := mul_nonneg (neg_nonneg.mpr (hcon 2)) (neg_nonneg.mpr (hcon 3))
    simp only [pairSum]
    nlinarith
  -- every corner value is forced to be `-1` …
  have hval : ∀ p, F p = -1 := by
    intro p
    have h1 := h p
    have h2 := (abs_le.mp (hF p)).1
    have h3 := hcon p
    nlinarith
  -- … but then the pair sum is `6`.
  have h0 := h 0
  simp only [pairSum, hval] at h0 hS
  norm_num at h0

/-- **Step 6 of Theorem 12.**  If four numbers in `[-1, 1]` satisfy the parity inequality at
every corner, then one of them is strictly positive and one is strictly negative. -/
theorem both_signs {F : Fin 4 → ℝ} (hF : ∀ i, |F i| ≤ 1)
    (h : ∀ p, (1 - F p ^ 2) / 12 ≤ -pairSum F) : (∃ i, 0 < F i) ∧ ∃ j, F j < 0 := by
  refine ⟨exists_pos_of_parity hF h, ?_⟩
  have h' : ∀ p, (1 - (-F p) ^ 2) / 12 ≤ -pairSum (fun i => -F i) := by
    intro p; rw [pairSum_neg, neg_sq]; exact h p
  obtain ⟨j, hj⟩ := exists_pos_of_parity (F := fun i => -F i) (fun i => by simpa using hF i) h'
  exact ⟨j, by linarith⟩

/-- Consequence for the sign colouring: under the hypotheses of `both_signs`, the colouring
`x ↦ decide (0 ≤ F x)` (zero is assigned to a fixed colour) is not constant on the four
corners. -/
theorem sign_colouring_not_mono {F : Fin 4 → ℝ} (hF : ∀ i, |F i| ≤ 1)
    (h : ∀ p, (1 - F p ^ 2) / 12 ≤ -pairSum F) :
    ∃ i j, decide (0 ≤ F i) ≠ decide (0 ≤ F j) := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := both_signs hF h
  refine ⟨i, j, ?_⟩
  have h1 : decide (0 ≤ F i) = true := decide_eq_true hi.le
  have h2 : decide (0 ≤ F j) = false := decide_eq_false (not_le.mpr hj)
  rw [h1, h2]; simp

end UnitSquare
