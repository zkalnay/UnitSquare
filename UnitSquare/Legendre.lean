module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Legendre polynomials through Bonnet's recurrence

The proof of Theorem 3 only uses the values `P_l(z)` of the Legendre polynomials at four
arguments, and only through Bonnet's recurrence
`(l + 1) P_{l+1}(z) = (2l + 1) z P_l(z) - l P_{l-1}(z)`, `P_0 = 1`, `P_1 = z`.
We therefore take the recurrence as the definition.

Main results:

* `UnitSquare.energy_antitone`: the quantity
  `E_l = P_l^2 + P_{l-1}^2 - 2 z P_l P_{l-1}` is non-increasing in `l` (Step 6 of Theorem 3);
* `UnitSquare.legendre_sq_le_energy`: `(1 - z^2) P_l^2 ≤ E_l`;
* `UnitSquare.abs_legendre_le_one`: `|P_l(z)| ≤ 1` for `|z| ≤ 1`;
* `UnitSquare.abs_legendre_lt_quarter`: a tail bound `|P_l(z)| < 1/4` for `l ≥ 16`
  from a single inequality on `E_16`.
-/

@[expose] public section

namespace UnitSquare

/-- `legendre z l` is the value `P_l(z)` of the `l`-th Legendre polynomial (normalised by
`P_l(1) = 1`), defined by Bonnet's recurrence. -/
noncomputable def legendre (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | l + 2 =>
      ((2 * (l : ℝ) + 3) * z * legendre z (l + 1) - ((l : ℝ) + 1) * legendre z l) / ((l : ℝ) + 2)

@[simp] theorem legendre_zero (z : ℝ) : legendre z 0 = 1 := by rw [legendre]

@[simp] theorem legendre_one (z : ℝ) : legendre z 1 = z := by rw [legendre]

theorem legendre_succ_succ (z : ℝ) (l : ℕ) :
    legendre z (l + 2) =
      ((2 * (l : ℝ) + 3) * z * legendre z (l + 1) - ((l : ℝ) + 1) * legendre z l) /
        ((l : ℝ) + 2) := by
  rw [legendre]

/-- Bonnet's recurrence in its usual form. -/
theorem bonnet (z : ℝ) (l : ℕ) :
    ((l : ℝ) + 2) * legendre z (l + 2) =
      (2 * (l : ℝ) + 3) * z * legendre z (l + 1) - ((l : ℝ) + 1) * legendre z l := by
  have h : ((l : ℝ) + 2) ≠ 0 := by positivity
  rw [legendre_succ_succ, mul_div_cancel₀ _ h]

/-- One step of the recurrence with explicit values; used to evaluate `P_l` at given points. -/
theorem legendre_step {z a b c : ℝ} {l : ℕ} (ha : legendre z l = a)
    (hb : legendre z (l + 1) = b)
    (hc : (2 * (l : ℝ) + 3) * z * b - ((l : ℝ) + 1) * a = ((l : ℝ) + 2) * c) :
    legendre z (l + 2) = c := by
  have h : ((l : ℝ) + 2) ≠ 0 := by positivity
  rw [legendre_succ_succ, ha, hb, hc, mul_div_cancel_left₀ _ h]

/-! ### Values at `±1` -/

theorem legendre_at_one_aux (l : ℕ) : legendre 1 l = 1 ∧ legendre 1 (l + 1) = 1 := by
  induction l with
  | zero => simp
  | succ n ih => exact ⟨ih.2, legendre_step ih.1 ih.2 (by ring)⟩

theorem legendre_at_one (l : ℕ) : legendre 1 l = 1 := (legendre_at_one_aux l).1

theorem legendre_at_neg_one_aux (l : ℕ) :
    legendre (-1) l = (-1) ^ l ∧ legendre (-1) (l + 1) = (-1) ^ (l + 1) := by
  induction l with
  | zero => simp
  | succ n ih => exact ⟨ih.2, legendre_step ih.1 ih.2 (by ring)⟩

theorem legendre_at_neg_one (l : ℕ) : legendre (-1) l = (-1) ^ l := (legendre_at_neg_one_aux l).1

/-! ### The energy `E_l` -/

/-- `energy z l` is `E_{l+1}(z) = P_{l+1}(z)^2 + P_l(z)^2 - 2 z P_{l+1}(z) P_l(z)`.
(The paper's `E_l` is `energy z (l - 1)`.) -/
noncomputable def energy (z : ℝ) (l : ℕ) : ℝ :=
  legendre z (l + 1) ^ 2 + legendre z l ^ 2 - 2 * z * legendre z (l + 1) * legendre z l

theorem energy_zero (z : ℝ) : energy z 0 = 1 - z ^ 2 := by
  simp only [energy, zero_add, legendre_one, legendre_zero]
  ring

/-- `(1 - z^2) P_{l+1}^2 ≤ E_{l+1}`. -/
theorem legendre_sq_le_energy (z : ℝ) (l : ℕ) :
    (1 - z ^ 2) * legendre z (l + 1) ^ 2 ≤ energy z l := by
  unfold energy
  nlinarith [sq_nonneg (legendre z l - z * legendre z (l + 1))]

/-- The identity behind the monotonicity of the energy:
`E_{l+1} - E_{l+2} = (1 - ((l+1)/(l+2))^2) (z P_{l+1} - P_l)^2`. -/
theorem energy_sub_energy_succ (z : ℝ) (l : ℕ) :
    energy z l - energy z (l + 1) =
      (1 - (((l : ℝ) + 1) / ((l : ℝ) + 2)) ^ 2) * (z * legendre z (l + 1) - legendre z l) ^ 2 := by
  have h : ((l : ℝ) + 2) ≠ 0 := by positivity
  have e : energy z (l + 1) = legendre z (l + 2) ^ 2 + legendre z (l + 1) ^ 2 -
      2 * z * legendre z (l + 2) * legendre z (l + 1) := rfl
  rw [e, legendre_succ_succ]
  unfold energy
  field_simp
  ring

theorem energy_succ_le (z : ℝ) (l : ℕ) : energy z (l + 1) ≤ energy z l := by
  have hl : (0 : ℝ) < (l : ℝ) + 2 := by positivity
  have h1 : ((l : ℝ) + 1) / ((l : ℝ) + 2) ≤ 1 := by
    rw [div_le_one hl]; linarith
  have h0 : 0 ≤ ((l : ℝ) + 1) / ((l : ℝ) + 2) := by positivity
  have h2 : 0 ≤ 1 - (((l : ℝ) + 1) / ((l : ℝ) + 2)) ^ 2 := by nlinarith
  have h3 := energy_sub_energy_succ z l
  nlinarith [mul_nonneg h2 (sq_nonneg (z * legendre z (l + 1) - legendre z l))]

/-- The energy is non-increasing (Step 6 of the proof of Theorem 3). -/
theorem energy_antitone (z : ℝ) : Antitone (energy z) :=
  antitone_nat_of_succ_le (energy_succ_le z)

theorem legendre_sq_le_one {z : ℝ} (hz : z ^ 2 < 1) (l : ℕ) : legendre z l ^ 2 ≤ 1 := by
  cases l with
  | zero => simp
  | succ k =>
    have h1 := legendre_sq_le_energy z k
    have h2 : energy z k ≤ energy z 0 := energy_antitone z (Nat.zero_le k)
    rw [energy_zero] at h2
    have h3 : (1 - z ^ 2) * legendre z (k + 1) ^ 2 ≤ (1 - z ^ 2) * 1 := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)

/-- `|P_l(z)| ≤ 1` on `[-1, 1]`. -/
theorem abs_legendre_le_one {z : ℝ} (hz : |z| ≤ 1) (l : ℕ) : |legendre z l| ≤ 1 := by
  rcases abs_le.mp hz with ⟨h1, h2⟩
  rcases eq_or_lt_of_le h2 with rfl | h2'
  · simp [legendre_at_one]
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp [legendre_at_neg_one]
  · have hz2 : z ^ 2 < 1 := by nlinarith
    exact (sq_le_one_iff_abs_le_one _).mp (legendre_sq_le_one hz2 l)

/-- Tail bound: if `E_16(z) < (1 - z^2)/16` then `|P_l(z)| < 1/4` for all `l ≥ 16`. -/
theorem abs_legendre_lt_quarter {z : ℝ} (hz : z ^ 2 < 1)
    (hE : energy z 15 < (1 - z ^ 2) / 16) {l : ℕ} (hl : 16 ≤ l) : |legendre z l| < 1 / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have h1 := legendre_sq_le_energy z k
  have h2 : energy z k ≤ energy z 15 := energy_antitone z (by omega)
  have h3 : (1 - z ^ 2) * legendre z (k + 1) ^ 2 < (1 - z ^ 2) * (1 / 4) ^ 2 := by
    have : (1 - z ^ 2) * (1 / 4) ^ 2 = (1 - z ^ 2) / 16 := by ring
    linarith
  have h4 : legendre z (k + 1) ^ 2 < (1 / 4) ^ 2 := lt_of_mul_lt_mul_left h3 (by linarith)
  exact abs_lt_of_sq_lt_sq h4 (by norm_num)

end UnitSquare
