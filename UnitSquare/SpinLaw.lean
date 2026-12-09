module

public import UnitSquare.BoundedL2
public import UnitSquare.Part2

/-!
# Theorem 12, Step 1: splitting off the continuous part of a radial spin law

Let `P` be a law of random colourings with radial pair correlations (`IsRadialLaw P ν`).  The
spins `s_x = spin (ω x)` are unit vectors of `L²(P)` with

  `⟪s_x, s_y⟫ = K(x - y) + λ·1_{x = y}`,   `K(z) = ∫ sinc(t|z|) dν(t)`,   `λ = 1 - K(0) ≥ 0`.

Following the paper, the continuous part `F_x` is the `L²`-limit of the averages of the spins
at `N + 1` distinct points within `1 / (N + 1)` of `x`.  The limit exists because the Gram
matrix of two such averages differs from `K` by at most `λ / (N + 1)` (`tendsto_inner_avgOf`).
We obtain

* `inner_FH_FH : ⟪F_x, F_y⟫ = K(x - y)` and `inner_sH_FH : ⟪s_y, F_x⟫ = K(y - x)`;
* the residuals `r_x = s_x - F_x` are orthogonal to every `F_y` and to each other, with
  `‖r_x‖² = λ` (`inner_FH_rH`, `inner_rH_rH`);
* `|F_x| ≤ 1` almost surely (`ae_abs_FH_le`);
* translations carry `F_x` to `F_{x + t}` (`comp_FH`);
* `x ↦ F_x` is continuous in `L²` (`continuous_FH`).

No positive definiteness of `K` is needed.
-/

@[expose] public section

-- Many lemmas below are stated in a context with `[IsProbabilityMeasure P]` and
-- `[IsFiniteMeasure ν]` (both follow from `IsRadialLaw P ν`) even when not all are used.
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### Spins -/

/-- The spin at `x` of a colouring. -/
def sf (x : E3) (ω : E3 → Bool) : ℝ := spin (ω x)

theorem measurable_sf (x : E3) : Measurable (sf x) :=
  (Measurable.of_discrete (f := spin)).comp (measurable_pi_apply x)

theorem sf_mul_self (x : E3) (ω : E3 → Bool) : sf x ω * sf x ω = 1 := by
  rcases spin_cases (ω x) with h | h <;> simp [sf, h]

theorem abs_sf (x : E3) (ω : E3 → Bool) : |sf x ω| = 1 := by
  rcases spin_cases (ω x) with h | h <;> simp [sf, h]

theorem bm_sf (x : E3) : BM (sf x) := ⟨measurable_sf x, 1, fun ω => (abs_sf x ω).le⟩

/-! ### The kernel -/

/-- The radial kernel `K(z) = ∫ sinc(t|z|) dν(t)`. -/
noncomputable def kern (ν : Measure ℝ) (z : E3) : ℝ := ∫ t, Real.sinc (t * ‖z‖) ∂ν

/-- The mass `λ = 1 - K(0)` of the spectral measure at infinity. -/
noncomputable def lam (ν : Measure ℝ) : ℝ := 1 - kern ν 0

theorem continuous_kern (ν : Measure ℝ) [IsFiniteMeasure ν] : Continuous (kern ν) := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun z => ?_) (fun z => ?_)
    (integrable_const 1) ?_
  · exact (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _
  · exact Eventually.of_forall fun t =>
      Real.continuous_sinc.comp (continuous_const.mul continuous_norm)

theorem kern_sub_comm (ν : Measure ℝ) (x y : E3) : kern ν (x - y) = kern ν (y - x) := by
  rw [kern, kern, norm_sub_rev]

variable {P : Measure (E3 → Bool)} {ν : Measure ℝ}

theorem lam_nonneg [IsFiniteMeasure ν] (h : IsRadialLaw P ν) : 0 ≤ lam ν := by
  have h1 : kern ν 0 = ν.real Set.univ := by simp [kern]
  have h2 : ν.real Set.univ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h.mass_le_one
    simpa [Measure.real] using this
  rw [lam, h1]
  linarith

variable [IsProbabilityMeasure P] [IsFiniteMeasure ν]

/-- The spin at `x` as a vector of `L²(P)`. -/
noncomputable def sH (P : Measure (E3 → Bool)) (x : E3) : Lp ℝ 2 P := toH P (sf x)

theorem inner_sH (h : IsRadialLaw P ν) (x y : E3) :
    ⟪sH P x, sH P y⟫_ℝ = kern ν (x - y) + if x = y then lam ν else 0 := by
  rw [sH, sH, inner_toH (bm_sf x) (bm_sf y)]
  by_cases hxy : x = y
  · subst hxy
    simp only [sf_mul_self, ↓reduceIte, sub_self, lam]
    simp
  · simp only [hxy, ↓reduceIte, add_zero]
    have := h.corr x y hxy
    simp only [sf]
    rw [this, kern, dist_eq_norm]

/-! ### Averages of spins -/

/-- The average of the spins at the points `a 0, …, a n`. -/
noncomputable def avgOf (P : Measure (E3 → Bool)) (a : ℕ → E3) (n : ℕ) : Lp ℝ 2 P :=
  ((n : ℝ) + 1)⁻¹ • ∑ i ∈ range (n + 1), sH P (a i)

theorem inner_avgOf (h : IsRadialLaw P ν) (a b : ℕ → E3) (n m : ℕ) :
    ⟪avgOf P a n, avgOf P b m⟫_ℝ = ((n : ℝ) + 1)⁻¹ * ((m : ℝ) + 1)⁻¹ *
      ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
        (kern ν (a i - b j) + if a i = b j then lam ν else 0) := by
  have e1 : ⟪∑ i ∈ range (n + 1), sH P (a i), ∑ j ∈ range (m + 1), sH P (b j)⟫_ℝ =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
        (kern ν (a i - b j) + if a i = b j then lam ν else 0) := by
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun j _ => inner_sH h _ _
  rw [avgOf, avgOf, real_inner_smul_left, real_inner_smul_right, e1]
  ring

/-- The Gram matrix of two averages: if all sample points `a i` are close to `x`, all `b j`
are close to `y`, and the `b j` are distinct, then the inner product of the averages is close
to `K(x - y)`; the diagonal terms contribute at most `λ / (m + 1)`. -/
theorem abs_inner_avgOf_sub_le (h : IsRadialLaw P ν) {a b : ℕ → E3} {n m : ℕ} {k ε : ℝ}
    (hb : ∀ j ≤ m, ∀ j' ≤ m, b j = b j' → j = j')
    (hk : ∀ i ≤ n, ∀ j ≤ m, |kern ν (a i - b j) - k| ≤ ε) :
    |⟪avgOf P a n, avgOf P b m⟫_ℝ - k| ≤ ε + lam ν / (m + 1) := by
  have hlam := lam_nonneg h
  rw [inner_avgOf h]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set c : ℝ := ((n : ℝ) + 1)⁻¹ * ((m : ℝ) + 1)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have e : c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
        (kern ν (a i - b j) + if a i = b j then lam ν else 0) - k =
      c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (kern ν (a i - b j) - k) +
        c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (if a i = b j then lam ν else 0) := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [hc]
    field_simp
    ring
  rw [e]
  have h1 : |c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (kern ν (a i - b j) - k)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (kern ν (a i - b j) - k)|
        ≤ c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), ε := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          exact hk i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = ε := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          push_cast
          rw [hc]
          field_simp
  have h2 : 0 ≤ c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
      (if a i = b j then lam ν else 0) :=
    mul_nonneg hc0 (sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · exact hlam
      · exact le_rfl)
  have h4 : ∀ i ∈ range (n + 1),
      ∑ j ∈ range (m + 1), (if a i = b j then lam ν else 0) ≤ lam ν := by
    intro i _
    by_cases hex : ∃ j ∈ range (m + 1), a i = b j
    · obtain ⟨j0, hj0, hj0'⟩ := hex
      have hite : ∀ j ∈ range (m + 1),
          (if a i = b j then lam ν else 0) = if j0 = j then lam ν else 0 := by
        intro j hj
        by_cases hjj : j0 = j
        · subst hjj
          simp [hj0']
        · have hne : a i ≠ b j := fun h' =>
            hjj (hb j0 (Nat.lt_succ_iff.mp (mem_range.mp hj0)) j
              (Nat.lt_succ_iff.mp (mem_range.mp hj)) (hj0'.symm.trans h'))
          simp [hne, hjj]
      rw [sum_congr rfl hite, sum_ite_eq]
      simp [hj0]
    · push Not at hex
      rw [sum_eq_zero fun j hj => by simp [hex j hj]]
      exact hlam
  have h3 : c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1),
      (if a i = b j then lam ν else 0) ≤ lam ν / (m + 1) := by
    calc c * ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (if a i = b j then lam ν else 0)
        ≤ c * ∑ i ∈ range (n + 1), lam ν :=
          mul_le_mul_of_nonneg_left (sum_le_sum h4) hc0
      _ = lam ν / (m + 1) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          push_cast
          rw [hc]
          field_simp
  have h5 := abs_le.mp h1
  rw [abs_le]
  constructor
  · linarith [h5.1]
  · linarith [h5.2]

theorem tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun N : ℕ => c / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

/-- Convergence of the Gram matrix of averages along a filter. -/
theorem tendsto_inner_avgOf (h : IsRadialLaw P ν) {ι : Type*} {l : Filter ι}
    {a b : ι → ℕ → E3} {n m : ι → ℕ} {x y : E3} {r : ι → ℝ}
    (hb : ∀ t, ∀ j ≤ m t, ∀ j' ≤ m t, b t j = b t j' → j = j')
    (ha' : ∀ t, ∀ i ≤ n t, ‖a t i - x‖ ≤ r t) (hb' : ∀ t, ∀ j ≤ m t, ‖b t j - y‖ ≤ r t)
    (hr : Tendsto r l (𝓝 0)) (hm : Tendsto (fun t => lam ν / ((m t : ℝ) + 1)) l (𝓝 0)) :
    Tendsto (fun t => ⟪avgOf P (a t) (n t), avgOf P (b t) (m t)⟫_ℝ) l
      (𝓝 (kern ν (x - y))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp (continuous_kern ν) (x - y) (ε / 2)
    (half_pos hε)
  have e1 : ∀ᶠ t in l, r t < δ / 2 := hr.eventually (gt_mem_nhds (half_pos hδ))
  have e2 : ∀ᶠ t in l, lam ν / ((m t : ℝ) + 1) < ε / 2 := hm.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [e1, e2] with t ht1 ht2
  rw [Real.dist_eq]
  have key := abs_inner_avgOf_sub_le h (a := a t) (b := b t) (n := n t) (m := m t)
    (k := kern ν (x - y)) (ε := ε / 2) (hb t) (fun i hi j hj => by
      have hd : dist (a t i - b t j) (x - y) < δ := by
        rw [dist_eq_norm]
        have e : a t i - b t j - (x - y) = (a t i - x) - (b t j - y) := by abel
        rw [e]
        calc ‖(a t i - x) - (b t j - y)‖ ≤ ‖a t i - x‖ + ‖b t j - y‖ := norm_sub_le _ _
          _ ≤ r t + r t := add_le_add (ha' t i hi) (hb' t j hj)
          _ < δ := by linarith
      have := hδ' _ hd
      rw [Real.dist_eq] at this
      exact this.le)
  linarith

/-! ### The sample points -/

/-- A fixed unit vector. -/
noncomputable def e0 : E3 := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h0
  have := norm_e0
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- The `i`-th sample point at level `N` near `x`. -/
noncomputable def pt (N i : ℕ) (x : E3) : E3 := x + (((i : ℝ) + 1) / ((N : ℝ) + 1) ^ 2) • e0

theorem pt_add (N i : ℕ) (x t : E3) : pt N i (x + t) = pt N i x + t := by
  simp only [pt]
  abel

theorem pt_injective (N : ℕ) (x : E3) {i j : ℕ} (hij : pt N i x = pt N j x) : i = j := by
  simp only [pt, add_right_inj] at hij
  have h1 := smul_left_injective ℝ e0_ne_zero hij
  have hN : ((N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := (div_left_inj₀ hN).mp h1
  exact Nat.cast_injective (add_right_cancel h2)

theorem norm_pt_sub {N i : ℕ} (hi : i ≤ N) (x : E3) : ‖pt N i x - x‖ ≤ 1 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
  rw [pt, add_sub_cancel_left, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hN]
  nlinarith

/-- The average of `N + 1` spins at distinct points within `1 / (N + 1)` of `x`. -/
noncomputable def avgH (P : Measure (E3 → Bool)) (N : ℕ) (x : E3) : Lp ℝ 2 P :=
  avgOf P (fun i => pt N i x) N

theorem tendsto_fst_atTop : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

theorem tendsto_snd_atTop : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

theorem tendsto_inner_avgH (h : IsRadialLaw P ν) (x y : E3) :
    Tendsto (fun n : ℕ × ℕ => ⟪avgH P n.1 x, avgH P n.2 y⟫_ℝ) atTop (𝓝 (kern ν (x - y))) := by
  change Tendsto (fun n : ℕ × ℕ => ⟪avgOf P (fun i => pt n.1 i x) n.1,
    avgOf P (fun j => pt n.2 j y) n.2⟫_ℝ) atTop (𝓝 (kern ν (x - y)))
  refine tendsto_inner_avgOf h (ι := ℕ × ℕ) (l := atTop) (a := fun n i => pt n.1 i x)
    (b := fun n j => pt n.2 j y) (n := fun n => n.1) (m := fun n => n.2) (x := x) (y := y)
    (r := fun n => 1 / ((n.1 : ℝ) + 1) + 1 / ((n.2 : ℝ) + 1))
    (fun n j _ j' _ hjj => pt_injective n.2 y hjj) (fun n i hi => ?_) (fun n j hj => ?_) ?_ ?_
  · have : (0 : ℝ) ≤ 1 / ((n.2 : ℝ) + 1) := by positivity
    linarith [norm_pt_sub hi x]
  · have : (0 : ℝ) ≤ 1 / ((n.1 : ℝ) + 1) := by positivity
    linarith [norm_pt_sub hj y]
  · have h1 : Tendsto (fun n : ℕ × ℕ => 1 / ((n.1 : ℝ) + 1)) atTop (𝓝 0) :=
      Tendsto.comp (f := Prod.fst) (g := fun N : ℕ => 1 / ((N : ℝ) + 1))
        (tendsto_const_div_nat 1) tendsto_fst_atTop
    have h2 : Tendsto (fun n : ℕ × ℕ => 1 / ((n.2 : ℝ) + 1)) atTop (𝓝 0) :=
      Tendsto.comp (f := Prod.snd) (g := fun N : ℕ => 1 / ((N : ℝ) + 1))
        (tendsto_const_div_nat 1) tendsto_snd_atTop
    simpa using h1.add h2
  · exact Tendsto.comp (f := Prod.snd) (g := fun N : ℕ => lam ν / ((N : ℝ) + 1))
      (tendsto_const_div_nat (lam ν)) tendsto_snd_atTop

theorem avgOf_zero (a : ℕ → E3) : avgOf P a 0 = sH P (a 0) := by simp [avgOf]

theorem tendsto_inner_sH_avgH (h : IsRadialLaw P ν) (y x : E3) :
    Tendsto (fun N : ℕ => ⟪sH P y, avgH P N x⟫_ℝ) atTop (𝓝 (kern ν (y - x))) := by
  have := tendsto_inner_avgOf h (l := atTop) (a := fun (_ : ℕ) (_ : ℕ) => y)
    (b := fun N j => pt N j x) (n := fun _ => 0) (m := fun N => N) (x := y) (y := x)
    (r := fun N => 1 / ((N : ℝ) + 1))
    (fun N j _ j' _ hjj => pt_injective N x hjj) (fun N i _ => by
      rw [sub_self, norm_zero]
      positivity) (fun N j hj => norm_pt_sub hj x) (tendsto_const_div_nat 1)
    (tendsto_const_div_nat (lam ν))
  simpa only [avgOf_zero, avgH] using this

theorem cauchySeq_avgH (h : IsRadialLaw P ν) (x : E3) : CauchySeq fun N => avgH P N x := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hG := tendsto_inner_avgH h x x
  have hd : Tendsto (fun N : ℕ => ⟪avgH P N x, avgH P N x⟫_ℝ) atTop (𝓝 (kern ν (x - x))) :=
    Tendsto.comp (f := fun N : ℕ => (N, N))
      (g := fun n : ℕ × ℕ => ⟪avgH P n.1 x, avgH P n.2 x⟫_ℝ) hG tendsto_atTop_diagonal
  have h11 : Tendsto (fun n : ℕ × ℕ => ⟪avgH P n.1 x, avgH P n.1 x⟫_ℝ) atTop
      (𝓝 (kern ν (x - x))) :=
    Tendsto.comp (f := Prod.fst) (g := fun N : ℕ => ⟪avgH P N x, avgH P N x⟫_ℝ) hd
      tendsto_fst_atTop
  have h22 : Tendsto (fun n : ℕ × ℕ => ⟪avgH P n.2 x, avgH P n.2 x⟫_ℝ) atTop
      (𝓝 (kern ν (x - x))) :=
    Tendsto.comp (f := Prod.snd) (g := fun N : ℕ => ⟪avgH P N x, avgH P N x⟫_ℝ) hd
      tendsto_snd_atTop
  have hsq : Tendsto (fun n : ℕ × ℕ => dist (avgH P n.1 x) (avgH P n.2 x) ^ 2) atTop (𝓝 0) := by
    have h3 := (h11.sub (hG.const_mul 2)).add h22
    have e0' : kern ν (x - x) - 2 * kern ν (x - x) + kern ν (x - x) = 0 := by ring
    rw [e0'] at h3
    refine h3.congr fun n => ?_
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h4 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h4
  refine h4.congr fun n => ?_
  simp [Real.sqrt_sq dist_nonneg]

/-! ### The continuous part -/

/-- The continuous part `F_x` of the spin at `x`, as a vector of `L²(P)`. -/
noncomputable def FH (P : Measure (E3 → Bool)) (x : E3) : Lp ℝ 2 P :=
  limUnder atTop fun N => avgH P N x

theorem tendsto_avgH (h : IsRadialLaw P ν) (x : E3) :
    Tendsto (fun N => avgH P N x) atTop (𝓝 (FH P x)) :=
  (cauchySeq_avgH h x).tendsto_limUnder

theorem inner_FH_FH (h : IsRadialLaw P ν) (x y : E3) : ⟪FH P x, FH P y⟫_ℝ = kern ν (x - y) := by
  have h1 : Tendsto (fun N => ⟪avgH P N x, avgH P N y⟫_ℝ) atTop (𝓝 ⟪FH P x, FH P y⟫_ℝ) :=
    (tendsto_avgH h x).inner (tendsto_avgH h y)
  exact tendsto_nhds_unique h1 (Tendsto.comp (f := fun N : ℕ => (N, N))
    (g := fun n : ℕ × ℕ => ⟪avgH P n.1 x, avgH P n.2 y⟫_ℝ) (tendsto_inner_avgH h x y)
    tendsto_atTop_diagonal)

theorem inner_sH_FH (h : IsRadialLaw P ν) (y x : E3) : ⟪sH P y, FH P x⟫_ℝ = kern ν (y - x) := by
  have h1 : Tendsto (fun N => ⟪sH P y, avgH P N x⟫_ℝ) atTop (𝓝 ⟪sH P y, FH P x⟫_ℝ) :=
    tendsto_const_nhds.inner (tendsto_avgH h x)
  exact tendsto_nhds_unique h1 (tendsto_inner_sH_avgH h y x)

/-- The residual `r_x = s_x - F_x`. -/
noncomputable def rH (P : Measure (E3 → Bool)) (x : E3) : Lp ℝ 2 P := sH P x - FH P x

theorem inner_FH_rH (h : IsRadialLaw P ν) (x y : E3) : ⟪FH P x, rH P y⟫_ℝ = 0 := by
  rw [rH, inner_sub_right, real_inner_comm, inner_sH_FH h, inner_FH_FH h, kern_sub_comm]
  ring

theorem inner_rH_rH (h : IsRadialLaw P ν) (x y : E3) :
    ⟪rH P x, rH P y⟫_ℝ = if x = y then lam ν else 0 := by
  have h1 : ⟪rH P x, rH P y⟫_ℝ = ⟪sH P x, rH P y⟫_ℝ - ⟪FH P x, rH P y⟫_ℝ := by
    rw [rH, inner_sub_left]
  rw [h1, inner_FH_rH h, sub_zero, rH, inner_sub_right, inner_sH h, inner_sH_FH h]
  ring

theorem continuous_FH (h : IsRadialLaw P ν) : Continuous (FH P) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun y => ‖FH P y - FH P x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun y : E3 => 2 * (kern ν 0 - kern ν (y - x))) (𝓝 x) (𝓝 0) := by
      have hc : Continuous fun y : E3 => 2 * (kern ν 0 - kern ν (y - x)) :=
        continuous_const.mul (continuous_const.sub
          ((continuous_kern ν).comp (continuous_id.sub continuous_const)))
      have := hc.tendsto x
      simpa using this
    refine h1.congr fun y => ?_
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_FH_FH h, inner_FH_FH h, inner_FH_FH h, sub_self, sub_self]
    ring
  have h4 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h4
  refine h4.congr fun y => ?_
  simp [Real.sqrt_sq (norm_nonneg _)]

/-! ### Bounds and representatives -/

/-- The average of spins as a function. -/
noncomputable def avgf (N : ℕ) (x : E3) (ω : E3 → Bool) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ i ∈ range (N + 1), sf (pt N i x) ω

theorem bm_avgf (N : ℕ) (x : E3) : BM (avgf N x) :=
  (BM.finset_sum _ fun _ _ => bm_sf _).const_mul _

theorem abs_avgf_le (N : ℕ) (x : E3) (ω : E3 → Bool) : |avgf N x ω| ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [avgf, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
  calc ((N : ℝ) + 1)⁻¹ * |∑ i ∈ range (N + 1), sf (pt N i x) ω|
      ≤ ((N : ℝ) + 1)⁻¹ * ∑ i ∈ range (N + 1), |sf (pt N i x) ω| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
    _ = 1 := by
        simp only [abs_sf, sum_const, card_range, nsmul_eq_mul, mul_one]
        push_cast
        field_simp

theorem avgH_eq_toH (N : ℕ) (x : E3) : avgH P N x = toH P (avgf N x) := by
  have h1 : toH P (avgf N x) =
      ((N : ℝ) + 1)⁻¹ • toH P (fun ω => ∑ i ∈ range (N + 1), sf (pt N i x) ω) :=
    toH_smul _ (BM.finset_sum _ fun _ _ => bm_sf _)
  rw [h1, toH_sum _ fun _ _ => bm_sf _]
  rfl

theorem ae_abs_FH_le (h : IsRadialLaw P ν) (x : E3) : ∀ᵐ ω ∂P, |FH P x ω| ≤ 1 := by
  have hu : FH P x ≤ toH P (fun _ => (1 : ℝ)) :=
    le_of_tendsto' (tendsto_avgH h x) fun N => by
      rw [avgH_eq_toH]
      exact toH_le_toH (bm_avgf N x) (BM.const 1) fun ω => (abs_le.mp (abs_avgf_le N x ω)).2
  have hl : toH P (fun _ => (-1 : ℝ)) ≤ FH P x :=
    ge_of_tendsto' (tendsto_avgH h x) fun N => by
      rw [avgH_eq_toH]
      exact toH_le_toH (BM.const (-1)) (bm_avgf N x) fun ω => (abs_le.mp (abs_avgf_le N x ω)).1
  rw [← Lp.coeFn_le] at hu hl
  filter_upwards [hu, hl, coeFn_toH (μ := P) (BM.const (Ω := E3 → Bool) 1),
    coeFn_toH (μ := P) (BM.const (Ω := E3 → Bool) (-1))] with ω h1 h2 h3 h4
  rw [h3] at h1
  rw [h4] at h2
  exact abs_le.mpr ⟨h2, h1⟩

/-- A representative of `F_x` bounded by one everywhere. -/
noncomputable def Fb (P : Measure (E3 → Bool)) (x : E3) (ω : E3 → Bool) : ℝ :=
  max (-1) (min 1 (FH P x ω))

theorem measurable_Fb (x : E3) : Measurable (Fb P x) :=
  measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (FH P x)).measurable)

theorem abs_Fb_le (x : E3) (ω : E3 → Bool) : |Fb P x ω| ≤ 1 := by
  rw [Fb, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem bm_Fb (x : E3) : BM (Fb P x) := ⟨measurable_Fb x, 1, abs_Fb_le x⟩

theorem Fb_ae_eq (h : IsRadialLaw P ν) (x : E3) : Fb P x =ᵐ[P] FH P x := by
  filter_upwards [ae_abs_FH_le h x] with ω hω
  have := abs_le.mp hω
  rw [Fb, min_eq_right this.2, max_eq_right this.1]

theorem toH_Fb (h : IsRadialLaw P ν) (x : E3) : toH P (Fb P x) = FH P x :=
  toH_coeFn_of_ae (bm_Fb x) (Fb_ae_eq h x)

/-- The residual `s_x - F_x` as a function. -/
noncomputable def rb (P : Measure (E3 → Bool)) (x : E3) (ω : E3 → Bool) : ℝ :=
  sf x ω - Fb P x ω

theorem bm_rb (x : E3) : BM (rb P x) := (bm_sf x).sub (bm_Fb x)

theorem toH_rb (h : IsRadialLaw P ν) (x : E3) : toH P (rb P x) = rH P x := by
  rw [rH, ← toH_Fb h x, sH, ← toH_sub (bm_sf x) (bm_Fb x)]
  rfl

/-! ### Translations -/

/-- Translation of colourings. -/
def shift (t : E3) (ω : E3 → Bool) : E3 → Bool := fun x => ω (x + t)

theorem measurable_shift (t : E3) : Measurable (shift t) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x + t)

theorem sf_shift (x t : E3) (ω : E3 → Bool) : sf x (shift t ω) = sf (x + t) ω := rfl

theorem measurePreserving_shift (h : IsRadialLaw P ν) (t : E3) :
    MeasurePreserving (shift t) P P :=
  ⟨measurable_shift t, h.translate t⟩

/-- Translation as an isometry of `L²(P)`. -/
noncomputable def shiftH (h : IsRadialLaw P ν) (t : E3) : Lp ℝ 2 P →ₗᵢ[ℝ] Lp ℝ 2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ (shift t) (measurePreserving_shift h t)

theorem coeFn_shiftH (h : IsRadialLaw P ν) (t : E3) (v : Lp ℝ 2 P) :
    shiftH h t v =ᵐ[P] fun ω => v (shift t ω) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_shift h t)

theorem shiftH_toH (h : IsRadialLaw P ν) (t : E3) {f : (E3 → Bool) → ℝ} (hf : BM f) :
    shiftH h t (toH P f) = toH P (fun ω => f (shift t ω)) := by
  symm
  apply toH_coeFn_of_ae (hf.comp (measurable_shift t))
  have h1 := coeFn_shiftH h t (toH P f)
  have h2 : (fun ω => toH P f (shift t ω)) =ᵐ[P] fun ω => f (shift t ω) :=
    (measurePreserving_shift h t).quasiMeasurePreserving.ae_eq_comp (coeFn_toH hf)
  exact (h1.trans h2).symm

theorem shiftH_sH (h : IsRadialLaw P ν) (t x : E3) : shiftH h t (sH P x) = sH P (x + t) := by
  rw [sH, shiftH_toH h t (bm_sf x)]
  rfl

theorem shiftH_avgH (h : IsRadialLaw P ν) (t : E3) (N : ℕ) (x : E3) :
    shiftH h t (avgH P N x) = avgH P N (x + t) := by
  simp only [avgH, avgOf, map_smul, map_sum, shiftH_sH, pt_add]

theorem shiftH_FH (h : IsRadialLaw P ν) (t x : E3) : shiftH h t (FH P x) = FH P (x + t) := by
  have h1 : Tendsto (fun N => shiftH h t (avgH P N x)) atTop (𝓝 (shiftH h t (FH P x))) :=
    ((shiftH h t).continuous.tendsto _).comp (tendsto_avgH h x)
  simp only [shiftH_avgH] at h1
  exact tendsto_nhds_unique h1 (tendsto_avgH h (x + t))

theorem Fb_shift (h : IsRadialLaw P ν) (t x : E3) :
    (fun ω => Fb P x (shift t ω)) =ᵐ[P] Fb P (x + t) := by
  have h1 := coeFn_shiftH h t (FH P x)
  rw [shiftH_FH] at h1
  filter_upwards [h1] with ω hω
  simp only [Fb]
  rw [hω]

theorem rb_shift (h : IsRadialLaw P ν) (t x : E3) :
    (fun ω => rb P x (shift t ω)) =ᵐ[P] rb P (x + t) := by
  filter_upwards [Fb_shift h t x] with ω hω
  simp only [rb, sf_shift]
  rw [hω]

end UnitSquare
