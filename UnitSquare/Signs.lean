module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Elementary facts about three and four signs

These are the pointwise identities used in Step 2 of the proof of Theorem 3 (Figure 4 of the
paper) and in Step 4 of the proof of Theorem 12.  The four signs `s0, s1, s2, s3` sit at the
vertices of a square in cyclic order, so the sides are `01, 12, 23, 30` and the diagonals are
`02, 13`.
-/

@[expose] public section

namespace UnitSquare

/-- A sign is a real number equal to `1` or `-1`. -/
def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

theorem IsSign.sq {x : ℝ} (h : IsSign x) : x ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

variable {s0 s1 s2 s3 : ℝ}

/-- On a square that is not monochromatic, the sum of the four side products is `≤ 0`
(it is `-4` on a checkerboard and `0` otherwise). -/
theorem side_sum_nonpos (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2) (h3 : IsSign s3)
    (hne : ¬(s0 = s1 ∧ s1 = s2 ∧ s2 = s3)) : s0 * s1 + s1 * s2 + s2 * s3 + s3 * s0 ≤ 0 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;>
    first | (norm_num; done) | exact absurd ⟨rfl, rfl, rfl⟩ hne

/-- The sum of the six pair products of four signs is `((s0 + s1 + s2 + s3)^2 - 4) / 2`. -/
theorem six_sum_eq (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2) (h3 : IsSign s3) :
    s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3 =
      ((s0 + s1 + s2 + s3) ^ 2 - 4) / 2 := by
  linear_combination (-1 / 2 : ℝ) * h0.sq + (-1 / 2 : ℝ) * h1.sq + (-1 / 2 : ℝ) * h2.sq +
    (-1 / 2 : ℝ) * h3.sq

/-- On a two-to-two split the six pair products sum to `-2`. -/
theorem six_sum_of_balanced (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2) (h3 : IsSign s3)
    (hbal : s0 + s1 + s2 + s3 = 0) :
    s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3 = -2 := by
  rw [six_sum_eq h0 h1 h2 h3, hbal]; norm_num

/-- On a three-to-one split the six pair products sum to `0`. -/
theorem six_sum_of_unbalanced (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2)
    (h3 : IsSign s3) (hne : ¬(s0 = s1 ∧ s1 = s2 ∧ s2 = s3)) (hbal : s0 + s1 + s2 + s3 ≠ 0) :
    s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3 = 0 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;>
    first | (norm_num; done) | exact absurd ⟨rfl, rfl, rfl⟩ hne | exact absurd (by norm_num) hbal

/-- On a square that is not monochromatic, the sum of all six pair products is `≤ 0`. -/
theorem six_sum_nonpos (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2) (h3 : IsSign s3)
    (hne : ¬(s0 = s1 ∧ s1 = s2 ∧ s2 = s3)) :
    s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3 ≤ 0 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;>
    first | (norm_num; done) | exact absurd ⟨rfl, rfl, rfl⟩ hne

/-- Step 4 of Theorem 12: on a square that is not monochromatic, `-1/2` times the sum of the
six pair products is the indicator of an even (two-to-two) split. -/
theorem even_split_indicator (h0 : IsSign s0) (h1 : IsSign s1) (h2 : IsSign s2)
    (h3 : IsSign s3) (hne : ¬(s0 = s1 ∧ s1 = s2 ∧ s2 = s3)) :
    -(1 / 2 : ℝ) * (s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3) =
      if s0 + s1 + s2 + s3 = 0 then 1 else 0 := by
  split_ifs with hbal
  · rw [six_sum_of_balanced h0 h1 h2 h3 hbal]; norm_num
  · rw [six_sum_of_unbalanced h0 h1 h2 h3 hne hbal]; norm_num

/-- For three signs, the sum of the three pair products is `3` when they agree and `-1`
otherwise (used for equation (1)). -/
theorem triple_sum_eq (h1 : IsSign s1) (h2 : IsSign s2) (h3 : IsSign s3) :
    s1 * s2 + s1 * s3 + s2 * s3 = if s1 = s2 ∧ s2 = s3 then 3 else -1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> norm_num

end UnitSquare
