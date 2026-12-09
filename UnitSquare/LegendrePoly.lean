module

public import UnitSquare.Legendre
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.Real.Sqrt

/-!
# Distinct Legendre polynomials differ somewhere on `[-1, 1]`

`legendre z l` was defined through Bonnet's recurrence as a function of `z`.  Here we realise it
as the evaluation of a polynomial of degree exactly `l` (`legendrePoly`), and deduce that for
`l ≠ m` there is a point `z ∈ [-1, 1]` with `P_l(z) ≠ P_m(z)` (`exists_legendre_ne`).  This is
what makes spherical harmonics of different degrees orthogonal.
-/

@[expose] public section

open Polynomial

namespace UnitSquare

/-- The Legendre polynomials, as polynomials. -/
noncomputable def legendrePoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | l + 2 => C (((l : ℝ) + 2)⁻¹) *
      (C (2 * (l : ℝ) + 3) * (legendrePoly (l + 1) * X) - C ((l : ℝ) + 1) * legendrePoly l)

theorem eval_legendrePoly (z : ℝ) : ∀ l : ℕ, (legendrePoly l).eval z = legendre z l
  | 0 => by simp [legendrePoly]
  | 1 => by simp [legendrePoly]
  | l + 2 => by
    rw [legendrePoly, legendre_succ_succ]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_legendrePoly z (l + 1),
      eval_legendrePoly z l]
    rw [div_eq_inv_mul]
    ring

theorem degree_legendrePoly : ∀ l : ℕ, (legendrePoly l).degree = l
  | 0 => by simp [legendrePoly]
  | 1 => by simp [legendrePoly]
  | l + 2 => by
    have h1 := degree_legendrePoly (l + 1)
    have h0 := degree_legendrePoly l
    have hc : ((l : ℝ) + 2)⁻¹ ≠ 0 := by positivity
    have ha : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
    have hb : ((l : ℝ) + 1) ≠ 0 := by positivity
    have hA : (C (2 * (l : ℝ) + 3) * (legendrePoly (l + 1) * X)).degree = ((l + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_C_mul ha, degree_mul_X, h1]
      rfl
    have hB : (C ((l : ℝ) + 1) * legendrePoly l).degree <
        (C (2 * (l : ℝ) + 3) * (legendrePoly (l + 1) * X)).degree := by
      rw [hA, degree_C_mul hb, h0]
      exact_mod_cast (by omega : l < l + 2)
    rw [legendrePoly, degree_C_mul hc, degree_sub_eq_left_of_degree_lt hB, hA]

theorem legendrePoly_injective : Function.Injective legendrePoly := by
  intro l m h
  have h' := congrArg degree h
  rw [degree_legendrePoly, degree_legendrePoly] at h'
  exact_mod_cast h'

/-- Legendre polynomials of different degrees differ at some point of `[-1, 1]`. -/
theorem exists_legendre_ne {l m : ℕ} (h : l ≠ m) :
    ∃ z : ℝ, z ∈ Set.Icc (-1 : ℝ) 1 ∧ legendre z l ≠ legendre z m := by
  by_contra hcon
  apply h
  apply legendrePoly_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num))
  intro z hz
  show eval z (legendrePoly l) = eval z (legendrePoly m)
  rw [eval_legendrePoly, eval_legendrePoly]
  by_contra hne
  exact hcon ⟨z, hz, hne⟩

end UnitSquare
