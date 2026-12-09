module

public import UnitSquare.FrameAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Coordinate frames and the law of a single vector of a Haar-random frame

Consequences of right invariance (`IsHaarFrame.map_act`):

* every unit coordinate vector `a` can be completed to a coordinate frame, so the law of
  `frameVec p a` does not depend on `a` (`IsHaarFrame.measurePreserving_frameVec`);
* a pair of unit coordinate vectors `a, b` with `a · b = z` can be moved to the standard position
  `(e₀, z e₀ + √(1 - z²) e₁)` (`exists_coordFrame_pair`);
* rotation about the first vector of the frame (`rotCoordFrame`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-! ### More on `dot` -/

theorem dot_smul_left (k : ℝ) (a b : Coord) : dot (k • a) b = k * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_smul_right (k : ℝ) (a b : Coord) : dot a (k • b) = k * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_vec_left (x y z : ℝ) (w : Coord) : dot ![x, y, z] w = x * w 0 + y * w 1 + z * w 2 := by
  simp [dot]

theorem dot_vec_right (w : Coord) (x y z : ℝ) : dot w ![x, y, z] = w 0 * x + w 1 * y + w 2 * z := by
  simp [dot]

/-- Cauchy–Schwarz for unit coordinate vectors. -/
theorem dot_sq_le_one {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1) : dot a b ^ 2 ≤ 1 := by
  have h := dot_self_nonneg (b - dot a b • a)
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_left, dot_smul_right,
    dot_smul_right, ha, hb, dot_comm b a] at h
  nlinarith

theorem dot_sub_smul_self {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1) :
    dot (b - dot a b • a) (b - dot a b • a) = 1 - dot a b ^ 2 := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_left, dot_smul_right,
    dot_smul_right, ha, hb, dot_comm b a]
  ring

/-! ### Completing coordinate frames -/

/-- The cross product of coordinate vectors. -/
def cross (a b : Coord) : Coord :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem isCoordFrame_cross {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1)
    (hab : dot a b = 0) : IsCoordFrame a b (cross a b) := by
  refine ⟨ha, hb, ?_, hab, ?_, ?_⟩
  · have h : dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
      simp only [cross, dot_vec]
      simp only [dot]
      ring
    rw [h, ha, hb, hab]; norm_num
  · simp only [cross, dot_vec_right]; ring
  · simp only [cross, dot_vec_right]; ring

/-- Every coordinate vector has a unit normal. -/
theorem exists_unit_perp (a : Coord) : ∃ b : Coord, dot b b = 1 ∧ dot a b = 0 := by
  by_cases h : a 0 ^ 2 + a 1 ^ 2 = 0
  · have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    refine ⟨![1, 0, 0], by simp, ?_⟩
    rw [dot_vec_right, h0]; ring
  · have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    set n := √(a 0 ^ 2 + a 1 ^ 2) with hn
    have hn2 : n ^ 2 = a 0 ^ 2 + a 1 ^ 2 := Real.sq_sqrt hpos.le
    have hn0 : n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨![-a 1 / n, a 0 / n, 0], ?_, ?_⟩
    · rw [dot_vec]
      field_simp
      linarith
    · rw [dot_vec_right]
      field_simp
      ring

theorem exists_coordFrame {a : Coord} (ha : dot a a = 1) : ∃ b c : Coord, IsCoordFrame a b c := by
  obtain ⟨b, hb, hab⟩ := exists_unit_perp a
  exact ⟨b, cross a b, isCoordFrame_cross ha hb hab⟩

/-- Two unit coordinate vectors `a, b` with `a · b = z` can be completed to a coordinate frame
`(a, b', c)` in which `b = z a + √(1 - z²) b'`. -/
theorem exists_coordFrame_pair {a b : Coord} (ha : dot a a = 1) (hb : dot b b = 1) :
    ∃ b' c : Coord, IsCoordFrame a b' c ∧ b = dot a b • a + √(1 - dot a b ^ 2) • b' := by
  set z := dot a b with hz
  set s := √(1 - z ^ 2) with hs
  have hz1 : z ^ 2 ≤ 1 := dot_sq_le_one ha hb
  have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  by_cases hs0 : s = 0
  · obtain ⟨b', hb', hab'⟩ := exists_unit_perp a
    refine ⟨b', cross a b', isCoordFrame_cross ha hb' hab', ?_⟩
    have h0 : dot (b - z • a) (b - z • a) = 0 := by
      rw [dot_sub_smul_self ha hb, ← hz, ← hs2, hs0]; norm_num
    have h1 : b - z • a = 0 := dot_self_eq_zero h0
    rw [hs0, zero_smul, add_zero]
    exact sub_eq_zero.mp h1
  · set b' : Coord := s⁻¹ • (b - z • a) with hb'
    have hb'1 : dot b' b' = 1 := by
      rw [hb', dot_smul_left, dot_smul_right, dot_sub_smul_self ha hb, ← hz, ← hs2]
      field_simp
    have hab' : dot a b' = 0 := by
      rw [hb', dot_smul_right, dot_sub_right, dot_smul_right, ha, ← hz]
      ring
    refine ⟨b', cross a b', isCoordFrame_cross ha hb'1 hab', ?_⟩
    rw [hb', smul_smul, mul_inv_cancel₀ hs0, one_smul]
    abel

/-- The coordinate frame of the rotation by `θ` about the first axis. -/
theorem rotCoordFrame (θ : ℝ) :
    IsCoordFrame ![1, 0, 0] ![0, Real.cos θ, Real.sin θ] ![0, -Real.sin θ, Real.cos θ] := by
  have h := Real.sin_sq_add_cos_sq θ
  refine ⟨by simp, ?_, ?_, by simp, by simp, ?_⟩
  · rw [dot_vec]; nlinarith
  · rw [dot_vec]; nlinarith
  · rw [dot_vec]; ring

/-! ### Linearity of `frameVec` -/

theorem frameVec_add (p : E3 × E3 × E3) (a b : Coord) :
    frameVec p (a + b) = frameVec p a + frameVec p b := fromCoord_add a b

theorem frameVec_act (p : E3 × E3 × E3) (a b c x : Coord) :
    frameVec (act p a b c) x = frameVec p (x 0 • a + x 1 • b + x 2 • c) := by
  simp only [frameVec, fromCoord, act_fst, act_snd_fst, act_snd_snd, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  module

theorem frameVec_vec (p : E3 × E3 × E3) (x y z : ℝ) :
    frameVec p ![x, y, z] = x • p.1 + y • p.2.1 + z • p.2.2 := by
  simp [frameVec, fromCoord]

/-! ### The law of one vector -/

variable {ρ : Measure (E3 × E3 × E3)}

/-- For a unit coordinate vector `a`, the vector `frameVec p a` has the same law as `p.1`. -/
theorem IsHaarFrame.measurePreserving_frameVec (hρ : IsHaarFrame ρ) {a : Coord}
    (ha : dot a a = 1) : MeasurePreserving (fun p => frameVec p a) ρ (ρ.map Prod.fst) := by
  obtain ⟨b, c, hq⟩ := exists_coordFrame ha
  refine ⟨measurable_frameVec a, ?_⟩
  have e : (fun p : E3 × E3 × E3 => frameVec p a) = Prod.fst ∘ fun p => act p a b c := rfl
  rw [e, ← Measure.map_map measurable_fst (measurable_act a b c), hρ.map_act hq]

theorem IsHaarFrame.ae_norm_fst (hρ : IsHaarFrame ρ) : ∀ᵐ x ∂(ρ.map Prod.fst), ‖x‖ = 1 := by
  have hm : MeasurableSet {x : E3 | ‖x‖ = 1} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [ae_map_iff measurable_fst.aemeasurable hm]
  filter_upwards [hρ.isFrame] with p hp using hp.normA

end UnitSquare
