module

public import UnitSquare.Parity
public import UnitSquare.GadgetRect
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lemma 11 in coordinates: twelve nearby unit squares

We assemble the gadget of Lemma 11 in coordinates with respect to a frame `(A, B, n)`:

* `gad_parity`: the twelve unit squares obtained from the three small rectangles have
  mod-2 vertex sum `{0, d}` with `d = (0, 0, 4 m s c)`;
* `coord_gadget`: for every countable set `E` of forbidden displacements and every `δ > 0`
  there is such a configuration, rotated about the `A`-axis, whose squares are within `δ` of
  the reference square and none of whose relevant displacements lies in `E` (Step 3).
-/

@[expose] public section

namespace UnitSquare

open MeasureTheory

/-- Parities are transported by additive maps. -/
theorem par_comp {V W : Type*} [AddCommGroup V] [AddCommGroup W] (col : W → ZMod 2)
    (f : V → W) (hf : ∀ x y, f (x + y) = f x + f y) (x a b : V) :
    par (col ∘ f) x a b = par col (f x) (f a) (f b) := by
  simp only [par, Function.comp_apply, hf]

/-- Parities are transported by affine maps `w ↦ p + f w`. -/
theorem par_comp_affine {V W : Type*} [AddCommGroup V] [AddCommGroup W] (col : W → ZMod 2)
    (p : W) (f : V → W) (hf : ∀ x y, f (x + y) = f x + f y) (x a b : V) :
    par (fun w => col (p + f w)) x a b = par col (p + f x) (f a) (f b) := by
  simp only [par, hf, add_assoc]

/-- **Lemma 11, Step 1.**  The parity of a small rectangle is the sum of the parities of its
four unit squares. -/
theorem Rect.par_eq (R : Rect) (col : Coord → ZMod 2) :
    par col R.x₀ R.h R.k =
      par col (R.base true true) (R.u true) (R.v true true) +
        par col (R.base true false) (R.u true) (R.v true false) +
        par col (R.base false true) (R.u false) (R.v false true) +
        par col (R.base false false) (R.u false) (R.v false false) := by
  have e1 : R.base true true = R.x₀ := by simp [Rect.base]
  have e2 : R.base true false = R.x₀ + R.h := by simp [Rect.base]
  have e3 : R.base false true = R.x₀ + R.k := by simp [Rect.base]
  have e4 : R.base false false = R.x₀ + R.k + R.h := by simp [Rect.base]
  rw [e1, e2, e3, e4]
  exact par_four col R.x₀ R.h R.k (R.u true) (R.u false) (R.v true true) (R.v true false)
    (R.v false true) (R.v false false) Rect.u_true (Rect.v_true true) (Rect.v_true false)

/-! ### The twelve squares before the generic rotation -/

/-- Base points of the twelve unit squares. -/
noncomputable def gadBase (m s c : ℝ) (g : Fin 3 × Bool × Bool) : Coord :=
  (rect m s c g.1).base g.2.1 g.2.2

/-- First sides of the twelve unit squares. -/
noncomputable def gadU (m s c : ℝ) (g : Fin 3 × Bool × Bool) : Coord :=
  (rect m s c g.1).u g.2.1

/-- Second sides of the twelve unit squares. -/
noncomputable def gadV (m s c : ℝ) (g : Fin 3 × Bool × Bool) : Coord :=
  (rect m s c g.1).v g.2.1 g.2.2

variable {m s c : ℝ}

/-- **Lemma 11, Steps 1 and 2.**  The twelve unit squares have symmetric difference
`{0, d}`: for every colouring the twelve parities sum to `col 0 + col d`. -/
theorem gad_parity (hsc : s ^ 2 + c ^ 2 = 1) (col : Coord → ZMod 2) :
    ∑ g, par col (gadBase m s c g) (gadU m s c g) (gadV m s c g) =
      col 0 + col (ptD m s c) := by
  have h3 := par_three col (ptU m s c) (ptV m s c) (ptW m s c) (ptX m s c)
  rw [ptW_sub_ptU, ptV_sub_ptU hsc, ptX_sub_ptU, ptV_sub_ptX, ptW_sub_ptX, ptZ_sub_ptX,
    ptU_add_ptV_sub_ptX, ptW_add_ptZ_sub_ptX] at h3
  have e0 := (rect m s c 0).par_eq col
  have e1 := (rect m s c 1).par_eq col
  have e2 := (rect m s c 2).par_eq col
  rw [rect_zero_x₀] at e0
  rw [rect_one_x₀] at e1
  rw [rect_two_x₀] at e2
  rw [e0, e1, e2] at h3
  rw [← h3]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, gadBase, gadU, gadV]
  ring

/-! ### The generic rotation (Step 3) -/

/-- The rotation about the `A`-axis with sine `t`. -/
noncomputable def rotT (t : ℝ) (w : Coord) : Coord := rot (√(1 - t ^ 2)) t w

theorem rotT_injective {w : Coord} (hw : w 1 ≠ 0 ∨ w 2 ≠ 0) :
    Function.Injective fun t => rotT t w :=
  fun _ _ h => (rot_param_injective hw h).2

/-- For a vector off the axis, only countably many rotations send it into a countable set. -/
theorem countable_bad {E : Set Coord} (hE : E.Countable) {w : Coord} (hw : w 1 ≠ 0 ∨ w 2 ≠ 0) :
    {t : ℝ | rotT t w ∈ E}.Countable :=
  hE.preimage_of_injOn (rotT_injective hw).injOn

theorem rotT_add (t : ℝ) (v w : Coord) : rotT t (v + w) = rotT t v + rotT t w := rot_add _ _ _ _

theorem rotT_sub (t : ℝ) (v w : Coord) : rotT t (v - w) = rotT t v - rotT t w := rot_sub _ _ _ _

theorem rotT_zero (t : ℝ) : rotT t 0 = 0 := rot_zero _ _

theorem dot_rotT {t : ℝ} (ht : t ^ 2 ≤ 1) (v w : Coord) : dot (rotT t v) (rotT t w) = dot v w := by
  refine dot_rot ?_ v w
  rw [Real.sq_sqrt (by linarith)]; ring

/-- A unit vector has coordinates of absolute value at most one. -/
theorem abs_coord_le_one {w : Coord} (hw : dot w w = 1) (i : Fin 3) : |w i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  simp only [dot] at hw
  have h0 := mul_self_nonneg (w 0)
  have h1 := mul_self_nonneg (w 1)
  have h2 := mul_self_nonneg (w 2)
  fin_cases i
  · show w 0 ^ 2 ≤ 1; nlinarith
  · show w 1 ^ 2 ≤ 1; nlinarith
  · show w 2 ^ 2 ≤ 1; nlinarith

namespace Rect

variable {R : Rect} {μ : ℝ}

theorem Small.u_off_axis (hR : R.Small μ) (hκ : R.κ ≠ 0) (σ : Bool) :
    R.u σ 1 ≠ 0 ∨ R.u σ 2 ≠ 0 := by
  by_contra hcon
  have h1 : R.u σ 1 = 0 := by by_contra h; exact hcon (Or.inl h)
  have h2 : R.u σ 2 = 0 := by by_contra h; exact hcon (Or.inr h)
  have hsum : R.u σ 1 ^ 2 + R.u σ 2 ^ 2 = R.κ ^ 2 / 4 := by
    have hH := hR.hH
    simp only [u, sideA]
    rcases sgn_cases σ with h | h <;> rw [h] <;> simp <;> linear_combination (R.κ ^ 2 / 4) * hH
  rw [h1, h2] at hsum
  have : R.κ ^ 2 = 0 := by linarith
  exact hκ (pow_eq_zero_iff two_ne_zero |>.mp this)

theorem Small.v_off_axis (hR : R.Small μ) (hμ : μ ≤ 1 / 2) (σ τ : Bool) :
    R.v σ τ 1 ≠ 0 ∨ R.v σ τ 2 ≠ 0 := by
  left
  have := hR.v_one_ge σ τ
  have := hR.mu_nonneg
  nlinarith

theorem Small.add_off_axis (hR : R.Small μ) (hμ : μ ≤ 1 / 2) (σ τ : Bool) :
    (R.u σ + R.v σ τ) 1 ≠ 0 ∨ (R.u σ + R.v σ τ) 2 ≠ 0 := by
  left
  have h1 := hR.v_one_ge σ τ
  have h2 := (abs_le.mp (hR.abs_u_one_le σ)).1
  have := hR.mu_nonneg
  rw [Pi.add_apply]
  nlinarith

theorem Small.sub_off_axis (hR : R.Small μ) (hμ : μ ≤ 1 / 2) (σ τ : Bool) :
    (R.u σ - R.v σ τ) 1 ≠ 0 ∨ (R.u σ - R.v σ τ) 2 ≠ 0 := by
  left
  have h1 := hR.v_one_ge σ τ
  have h2 := (abs_le.mp (hR.abs_u_one_le σ)).2
  have := hR.mu_nonneg
  rw [Pi.sub_apply]
  nlinarith

end Rect

/-- **Lemma 11 in coordinates.**  Let `E` be a countable set of displacements and `δ > 0`.
There are a displacement `d ≠ 0` with `|d| < δ` and twelve unit squares
`(x g; u g, v g)`, indexed by `g : Fin 3 × Bool × Bool`, such that

* each square is within `δ` of the reference square `(0; e₀, e₁)`, corner by corner
  (base point, first side, second side);
* none of `d`, `u g`, `v g`, `u g ± v g` lies in `E`;
* the mod-2 sum of the vertex sets of the twelve squares is `{0, d}`. -/
theorem coord_gadget {E : Set Coord} (hE : E.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : Coord) (x u v : Fin 3 × Bool × Bool → Coord),
      d ≠ 0 ∧ dot d d < δ ^ 2 ∧ d ∉ E ∧
      (∀ g, dot (u g) (u g) = 1 ∧ dot (v g) (v g) = 1 ∧ dot (u g) (v g) = 0) ∧
      (∀ g, dot (x g) (x g) < δ ^ 2 ∧
        dot (u g - Pi.single 0 1) (u g - Pi.single 0 1) < δ ^ 2 ∧
        dot (v g - Pi.single 1 1) (v g - Pi.single 1 1) < δ ^ 2) ∧
      (∀ g, u g ∉ E ∧ v g ∉ E ∧ u g + v g ∉ E ∧ u g - v g ∉ E) ∧
      ∀ col : Coord → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col 0 + col d := by
  -- parameters
  obtain ⟨μ, hμ0, hμh, hμδ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 2 ∧ μ ≤ δ ^ 2 / 16 :=
    ⟨min (1 / 2) (δ ^ 2 / 16), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hμ2 : μ ^ 2 ≤ μ / 2 := by nlinarith
  set c : ℝ := √(1 - μ ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hsc : μ ^ 2 + c ^ 2 = 1 := by rw [hc2]; ring
  have hm : 0 < μ / 2 := by positivity
  have hsmall : ∀ i, (rect (μ / 2) μ c i).Small μ :=
    rect_small hm hμ0 hc hsc (by linarith) le_rfl (by linarith)
  have hκ : ∀ i, (rect (μ / 2) μ c i).κ ≠ 0 := rect_kappa_ne_zero hm hc
  -- the countable set of bad rotation parameters
  have hD : ptD (μ / 2) μ c 1 ≠ 0 ∨ ptD (μ / 2) μ c 2 ≠ 0 := by
    right
    have : ptD (μ / 2) μ c 2 = 4 * (μ / 2) * μ * c := by simp [ptD]
    rw [this]; positivity
  set bad : Set ℝ := {t | rotT t (ptD (μ / 2) μ c) ∈ E} ∪ ⋃ g : Fin 3 × Bool × Bool,
    ({t | rotT t (gadU (μ / 2) μ c g) ∈ E} ∪ {t | rotT t (gadV (μ / 2) μ c g) ∈ E} ∪
      {t | rotT t (gadU (μ / 2) μ c g + gadV (μ / 2) μ c g) ∈ E} ∪
      {t | rotT t (gadU (μ / 2) μ c g - gadV (μ / 2) μ c g) ∈ E}) with hbaddef
  have hbad : bad.Countable := by
    refine (countable_bad hE hD).union (Set.countable_iUnion fun g => ?_)
    exact (((countable_bad hE ((hsmall g.1).u_off_axis (hκ g.1) g.2.1)).union
      (countable_bad hE ((hsmall g.1).v_off_axis hμh g.2.1 g.2.2))).union
      (countable_bad hE ((hsmall g.1).add_off_axis hμh g.2.1 g.2.2))).union
      (countable_bad hE ((hsmall g.1).sub_off_axis hμh g.2.1 g.2.2))
  -- a good parameter `t ∈ (0, μ)`
  obtain ⟨t, ht, htbad⟩ : ∃ t ∈ Set.Ioo 0 μ, t ∉ bad := by
    by_contra hcon
    have hsub : Set.Ioo 0 μ ⊆ bad := fun t ht => by
      by_contra h; exact hcon ⟨t, ht, h⟩
    have h0 : volume (Set.Ioo 0 μ) = 0 := measure_mono_null hsub (hbad.measure_zero volume)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨ht0, htμ⟩ := ht
  have ht1 : t ^ 2 ≤ 1 := by nlinarith
  have hbad' : ∀ g, rotT t (gadU (μ / 2) μ c g) ∉ E ∧ rotT t (gadV (μ / 2) μ c g) ∉ E ∧
      rotT t (gadU (μ / 2) μ c g + gadV (μ / 2) μ c g) ∉ E ∧
      rotT t (gadU (μ / 2) μ c g - gadV (μ / 2) μ c g) ∉ E := by
    intro g
    have hg : t ∉ ({t | rotT t (gadU (μ / 2) μ c g) ∈ E} ∪ {t | rotT t (gadV (μ / 2) μ c g) ∈ E} ∪
        {t | rotT t (gadU (μ / 2) μ c g + gadV (μ / 2) μ c g) ∈ E} ∪
        {t | rotT t (gadU (μ / 2) μ c g - gadV (μ / 2) μ c g) ∈ E} : Set ℝ) :=
      fun h => htbad (Or.inr (Set.mem_iUnion.mpr ⟨g, h⟩))
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hg
    exact ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2⟩
  have hDbad : rotT t (ptD (μ / 2) μ c) ∉ E := fun h => htbad (Or.inl h)
  -- unit squares
  have hunit : ∀ g, dot (rotT t (gadU (μ / 2) μ c g)) (rotT t (gadU (μ / 2) μ c g)) = 1 ∧
      dot (rotT t (gadV (μ / 2) μ c g)) (rotT t (gadV (μ / 2) μ c g)) = 1 ∧
      dot (rotT t (gadU (μ / 2) μ c g)) (rotT t (gadV (μ / 2) μ c g)) = 0 := by
    intro g
    rw [dot_rotT ht1, dot_rotT ht1, dot_rotT ht1]
    exact (hsmall g.1).unit g.2.1 g.2.2
  refine ⟨rotT t (ptD (μ / 2) μ c), fun g => rotT t (gadBase (μ / 2) μ c g),
    fun g => rotT t (gadU (μ / 2) μ c g), fun g => rotT t (gadV (μ / 2) μ c g),
    ?_, ?_, hDbad, hunit, ?_, ?_, ?_⟩
  · -- `d ≠ 0`
    intro h0
    have h1 : dot (rotT t (ptD (μ / 2) μ c)) (rotT t (ptD (μ / 2) μ c)) = 0 := by
      rw [h0]; simp [dot]
    rw [dot_rotT ht1, dot_ptD_self] at h1
    have : 0 < 16 * (μ / 2) ^ 2 * μ ^ 2 * c ^ 2 := by positivity
    linarith
  · -- `|d| < δ`
    rw [dot_rotT ht1, dot_ptD_self]
    have h1 : μ ^ 2 * c ^ 2 ≤ 1 := by nlinarith [sq_nonneg μ, sq_nonneg c]
    have h2 : 16 * (μ / 2) ^ 2 * μ ^ 2 * c ^ 2 = 4 * μ ^ 2 * (μ ^ 2 * c ^ 2) := by ring
    nlinarith [sq_nonneg μ]
  · -- closeness
    intro g
    obtain ⟨hu1, hv1, -⟩ := hunit g
    refine ⟨?_, ?_, ?_⟩
    · rw [dot_rotT ht1]
      have h1 := (hsmall g.1).dot_base_le g.2.1 g.2.2
      have h2 := dot_rect_x₀_le (m := μ / 2) hsc g.1
      have h3 : dot (gadBase (μ / 2) μ c g) (gadBase (μ / 2) μ c g) ≤
          3 * ((μ / 2) ^ 2 + 2 * μ ^ 2) := by
        unfold gadBase; linarith
      nlinarith
    · rw [dot_sub_single _ hu1 0]
      have h1 := (hsmall g.1).u_zero_ge g.2.1
      have h2 : rotT t (gadU (μ / 2) μ c g) 0 = (rect (μ / 2) μ c g.1).u g.2.1 0 := by
        simp [rotT, gadU]
      rw [h2]
      nlinarith
    · rw [dot_sub_single _ hv1 1]
      have hv0 : dot (gadV (μ / 2) μ c g) (gadV (μ / 2) μ c g) = 1 :=
        ((hsmall g.1).unit g.2.1 g.2.2).2.1
      have h1 : 1 - 2 * μ ^ 2 ≤ gadV (μ / 2) μ c g 1 := (hsmall g.1).v_one_ge g.2.1 g.2.2
      have h2 := abs_le.mp (abs_coord_le_one hv0 2)
      have h3 := abs_le.mp (abs_coord_le_one hv0 1)
      have hC0 : 0 ≤ √(1 - t ^ 2) := Real.sqrt_nonneg _
      have hC : 1 - t ^ 2 ≤ √(1 - t ^ 2) :=
        one_sub_le_of_sq hC0 (Real.sq_sqrt (by linarith)) (sq_nonneg t)
      have h4 : rotT t (gadV (μ / 2) μ c g) 1 =
          √(1 - t ^ 2) * gadV (μ / 2) μ c g 1 - t * gadV (μ / 2) μ c g 2 := by
        simp [rotT]
      rw [h4]
      have h5 : (1 - t ^ 2) * (1 - 2 * μ ^ 2) ≤ √(1 - t ^ 2) * gadV (μ / 2) μ c g 1 :=
        mul_le_mul hC h1 (by nlinarith) hC0
      have h6 : t * gadV (μ / 2) μ c g 2 ≤ t := by nlinarith [h2.2]
      nlinarith [sq_nonneg t, sq_nonneg μ, mul_nonneg (sq_nonneg t) (sq_nonneg μ)]
  · -- genericity
    intro g
    obtain ⟨h1, h2, h3, h4⟩ := hbad' g
    exact ⟨h1, h2, by rw [← rotT_add]; exact h3, by rw [← rotT_sub]; exact h4⟩
  · -- parity
    intro col
    have h := gad_parity (m := μ / 2) hsc (col ∘ rotT t)
    simp only [par_comp col (rotT t) (rotT_add t)] at h
    rw [h, Function.comp_apply, Function.comp_apply, rotT_zero]

end UnitSquare
