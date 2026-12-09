module

public import UnitSquare.GadgetCoord

/-!
# Lemma 11 in coordinates: the three small rectangles

Step 2 of the proof of Lemma 11.  In the `(B, n)`-plane take (Figure 9, after a translation
putting the first point of the final pair at the origin, and with a rational parametrisation)

  `U = (-m c², m s c)`, `V = (m s², m s c)`, `W = (-m c², 3 m s c)`, `Z = V + W - U`,
  `X = (m (s² - c²), 2 m s c)`,

where `s² + c² = 1`.  Then `UVZW` is a rectangle with sides `m` and `2 m s c`, the point `X`
lies on the circles with diameters `UV` and `WZ`, and the three rectangles

  `UVZW`,  `U X V (U + V - X)`,  `W X Z (W + Z - X)`

have symmetric difference `{U + V - X, W + Z - X} = {0, (0, 4 m s c)}`.
Each rectangle has a side `h` in the direction `(0, 1)`, `(s, c)`, `(-s, c)` respectively,
which is within `O(s)` of the normal `n`.
-/

@[expose] public section

namespace UnitSquare

/-- The point `U`. -/
def ptU (m s c : ℝ) : Coord := ![0, -(m * c ^ 2), m * s * c]

/-- The point `V`. -/
def ptV (m s c : ℝ) : Coord := ![0, m * s ^ 2, m * s * c]

/-- The point `W`. -/
def ptW (m s c : ℝ) : Coord := ![0, -(m * c ^ 2), 3 * m * s * c]

/-- The point `X`, on the circles with diameters `UV` and `WZ`. -/
def ptX (m s c : ℝ) : Coord := ![0, m * (s ^ 2 - c ^ 2), 2 * m * s * c]

/-- The displacement `d = (0, 0, 4 m s c)` between the two points of odd incidence. -/
def ptD (m s c : ℝ) : Coord := ![0, 0, 4 * m * s * c]

/-- The three rectangles `UVZW`, `UXV·`, `XWZ·`, each with its near-normal side first. -/
def rect (m s c : ℝ) : Fin 3 → Rect :=
  ![⟨ptU m s c, 2 * m * s * c, m, 0, 1⟩, ⟨ptU m s c, m * s, m * c, s, c⟩,
    ⟨ptX m s c, m * s, m * c, -s, c⟩]

variable {m s c : ℝ}

/-! ### The vector identities of Figure 9 -/

theorem ptW_sub_ptU : ptW m s c - ptU m s c = (rect m s c 0).h := by
  ext i; fin_cases i <;> simp [ptW, ptU, rect, Rect.h, rectH]; ring

theorem ptV_sub_ptU (hsc : s ^ 2 + c ^ 2 = 1) : ptV m s c - ptU m s c = (rect m s c 0).k := by
  ext i; fin_cases i <;> simp [ptV, ptU, rect, Rect.k, rectK]
  linear_combination m * hsc

theorem ptX_sub_ptU : ptX m s c - ptU m s c = (rect m s c 1).h := by
  ext i; fin_cases i <;> simp [ptX, ptU, rect, Rect.h, rectH] <;> ring

theorem ptV_sub_ptX : ptV m s c - ptX m s c = (rect m s c 1).k := by
  ext i; fin_cases i <;> simp [ptV, ptX, rect, Rect.k, rectK] <;> ring

theorem ptW_sub_ptX : ptW m s c - ptX m s c = (rect m s c 2).h := by
  ext i; fin_cases i <;> simp [ptW, ptX, rect, Rect.h, rectH] <;> ring

theorem ptZ_sub_ptX :
    ptV m s c + ptW m s c - ptU m s c - ptX m s c = (rect m s c 2).k := by
  ext i; fin_cases i <;> simp [ptV, ptW, ptU, ptX, rect, Rect.k, rectK] <;> ring

theorem ptU_add_ptV_sub_ptX : ptU m s c + ptV m s c - ptX m s c = 0 := by
  ext i; fin_cases i <;> simp [ptU, ptV, ptX] <;> ring

theorem ptW_add_ptZ_sub_ptX :
    ptW m s c + (ptV m s c + ptW m s c - ptU m s c) - ptX m s c = ptD m s c := by
  ext i; fin_cases i <;> simp [ptU, ptV, ptW, ptX, ptD] <;> ring

@[simp] theorem rect_zero_x₀ : (rect m s c 0).x₀ = ptU m s c := rfl
@[simp] theorem rect_one_x₀ : (rect m s c 1).x₀ = ptU m s c := rfl
@[simp] theorem rect_two_x₀ : (rect m s c 2).x₀ = ptX m s c := rfl

/-! ### Smallness -/

theorem dot_ptU_self (hsc : s ^ 2 + c ^ 2 = 1) : dot (ptU m s c) (ptU m s c) = m ^ 2 * c ^ 2 := by
  simp only [ptU, dot_vec]; linear_combination (m ^ 2 * c ^ 2) * hsc

theorem dot_ptX_self (hsc : s ^ 2 + c ^ 2 = 1) : dot (ptX m s c) (ptX m s c) = m ^ 2 := by
  simp only [ptX, dot_vec]; linear_combination (m ^ 2 * (s ^ 2 + c ^ 2 + 1)) * hsc

theorem dot_ptD_self : dot (ptD m s c) (ptD m s c) = 16 * m ^ 2 * s ^ 2 * c ^ 2 := by
  simp only [ptD, dot_vec]; ring

/-- All three rectangles are small when `2 m ≤ μ` and `s ≤ μ ≤ 1`. -/
theorem rect_small {μ : ℝ} (hm : 0 < m) (hs : 0 < s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1)
    (hmμ : 2 * m ≤ μ) (hsμ : s ≤ μ) (hμ : μ ≤ 1) (i : Fin 3) : (rect m s c i).Small μ := by
  have hs1 : s ≤ 1 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hsc1 : s * c ≤ 1 := by nlinarith
  have hms : m * s ≤ m := by nlinarith
  have hmc : m * c ≤ m := by nlinarith
  fin_cases i
  · refine ⟨by simp [rect], by simp [rect], ?_, ?_, ?_, ?_, hμ⟩
    · show 0 ≤ 2 * m * s * c; positivity
    · show 2 * m * s * c ≤ μ; nlinarith [mul_pos hm hs, mul_pos (mul_pos hm hs) hc]
    · show |m| ≤ μ; rw [abs_of_pos hm]; linarith
    · show |(0 : ℝ)| ≤ μ; rw [abs_zero]; linarith
  · refine ⟨hsc, hc.le, ?_, ?_, ?_, ?_, hμ⟩
    · show 0 ≤ m * s; positivity
    · show m * s ≤ μ; linarith
    · show |m * c| ≤ μ; rw [abs_of_pos (mul_pos hm hc)]; linarith
    · show |s| ≤ μ; rw [abs_of_pos hs]; exact hsμ
  · refine ⟨?_, hc.le, ?_, ?_, ?_, ?_, hμ⟩
    · show (-s) ^ 2 + c ^ 2 = 1; rw [neg_sq]; exact hsc
    · show 0 ≤ m * s; positivity
    · show m * s ≤ μ; linarith
    · show |m * c| ≤ μ; rw [abs_of_pos (mul_pos hm hc)]; linarith
    · show |-s| ≤ μ; rw [abs_neg, abs_of_pos hs]; exact hsμ

theorem rect_kappa_ne_zero (hm : 0 < m) (hc : 0 < c) (i : Fin 3) : (rect m s c i).κ ≠ 0 := by
  fin_cases i
  · exact hm.ne'
  · exact (mul_pos hm hc).ne'
  · exact (mul_pos hm hc).ne'

theorem dot_rect_x₀_le (hsc : s ^ 2 + c ^ 2 = 1) (i : Fin 3) :
    dot (rect m s c i).x₀ (rect m s c i).x₀ ≤ m ^ 2 := by
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  fin_cases i
  · show dot (ptU m s c) (ptU m s c) ≤ m ^ 2
    rw [dot_ptU_self hsc]; nlinarith [sq_nonneg m]
  · show dot (ptU m s c) (ptU m s c) ≤ m ^ 2
    rw [dot_ptU_self hsc]; nlinarith [sq_nonneg m]
  · show dot (ptX m s c) (ptX m s c) ≤ m ^ 2
    rw [dot_ptX_self hsc]

end UnitSquare
