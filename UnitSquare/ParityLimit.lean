module

public import UnitSquare.ParityTest
public import UnitSquare.Rounding

/-!
# Theorem 12, Steps 5–6: the parity inequality, and both signs at every fixed square

Let `(p; A, B)` be a fixed unit square.  Lemma 11 gives gadgets converging to it: twelve
generic unit squares within `1 / (n + 1)` of `(p; A, B)` whose symmetric difference is a pair
`{p, p + d_n}` with `d_n → 0` outside the exceptional set.  For each gadget `gadget_test` gives

  `(1 - F_p F_{p + d_n}) / 2 ≤ ∑_g -(1/2) ∑_{i<j} F_{g,i} F_{g,j}`   almost surely.

Both sides converge in `L²` (the continuous parts are `L²`-continuous and bounded by one), and
the cone of nonnegative functions is closed in `L²`, so in the limit

  `(1 - F_p²) / 12 ≤ -∑_{i<j} F_i F_j`   almost surely   (`ae_parity_base`),

the sum being over the corners of `(p; A, B)`.  Applying this to the same square based at each
of its four corners and using the algebra of Step 6 (`sign_colouring_not_mono`), the signs of
the continuous part at the four corners are almost surely not all equal (`ae_not_mono_sign`).
-/

@[expose] public section

-- Lemmas are stated in a context with `[IsProbabilityMeasure P]` and `[IsFiniteMeasure ν]`
-- (both follow from `IsRadialLaw P ν`) even when not all are used.
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

variable {P : Measure (E3 → Bool)} {ν : Measure ℝ} [IsProbabilityMeasure P] [IsFiniteMeasure ν]

/-! ### Continuity in `L²` of the expressions involved -/

/-- The product of two continuous parts as a vector of `L²(P)`. -/
noncomputable def pairH (P : Measure (E3 → Bool)) (a b : E3) : Lp ℝ 2 P :=
  toH P (fun ω => Fb P a ω * Fb P b ω)

theorem continuous_pairH (h : IsRadialLaw P ν) :
    Continuous fun ab : E3 × E3 => pairH P ab.1 ab.2 := by
  refine continuous_toH_mul (F := fun ab : E3 × E3 => Fb P ab.1) (G := fun ab => Fb P ab.2)
    (fun _ => bm_Fb _) (fun _ => bm_Fb _) (fun _ ω => abs_Fb_le _ ω) (fun _ ω => abs_Fb_le _ ω)
    ?_ ?_
  · simp only [toH_Fb h]
    exact (continuous_FH h).comp continuous_fst
  · simp only [toH_Fb h]
    exact (continuous_FH h).comp continuous_snd

theorem continuous_toH_six (h : IsRadialLaw P ν) :
    Continuous fun t : E3 × E3 × E3 =>
      toH P (fun ω => six (fun y => Fb P y ω) t.1 t.2.1 t.2.2) := by
  have e : (fun t : E3 × E3 × E3 => toH P (fun ω => six (fun y => Fb P y ω) t.1 t.2.1 t.2.2)) =
      fun t => pairH P t.1 (t.1 + t.2.1) + pairH P t.1 (t.1 + t.2.2) +
        pairH P t.1 (t.1 + t.2.1 + t.2.2) + pairH P (t.1 + t.2.1) (t.1 + t.2.2) +
        pairH P (t.1 + t.2.1) (t.1 + t.2.1 + t.2.2) +
        pairH P (t.1 + t.2.2) (t.1 + t.2.1 + t.2.2) := by
    funext t
    rw [toH_six (fun y => bm_Fb (P := P) y)]
    rfl
  rw [e]
  have c := continuous_pairH h
  have c1 : Continuous fun t : E3 × E3 × E3 => pairH P t.1 (t.1 + t.2.1) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1, t.1 + t.2.1)) (by fun_prop)
  have c2 : Continuous fun t : E3 × E3 × E3 => pairH P t.1 (t.1 + t.2.2) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1, t.1 + t.2.2)) (by fun_prop)
  have c3 : Continuous fun t : E3 × E3 × E3 => pairH P t.1 (t.1 + t.2.1 + t.2.2) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1, t.1 + t.2.1 + t.2.2)) (by fun_prop)
  have c4 : Continuous fun t : E3 × E3 × E3 => pairH P (t.1 + t.2.1) (t.1 + t.2.2) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1 + t.2.1, t.1 + t.2.2)) (by fun_prop)
  have c5 : Continuous fun t : E3 × E3 × E3 => pairH P (t.1 + t.2.1) (t.1 + t.2.1 + t.2.2) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1 + t.2.1, t.1 + t.2.1 + t.2.2)) (by fun_prop)
  have c6 : Continuous fun t : E3 × E3 × E3 => pairH P (t.1 + t.2.2) (t.1 + t.2.1 + t.2.2) :=
    c.comp (f := fun t : E3 × E3 × E3 => (t.1 + t.2.2, t.1 + t.2.1 + t.2.2)) (by fun_prop)
  exact ((((c1.add c2).add c3).add c4).add c5).add c6

theorem continuous_toH_endpoint (h : IsRadialLaw P ν) (p : E3) :
    Continuous fun q : E3 => toH P (fun ω => (1 - Fb P p ω * Fb P q ω) / 2) := by
  have e : (fun q : E3 => toH P (fun ω => (1 - Fb P p ω * Fb P q ω) / 2)) =
      fun q => (1 / 2 : ℝ) • (toH P (fun _ => (1 : ℝ)) - pairH P p q) := by
    funext q
    rw [pairH, ← toH_sub (BM.const 1) ((bm_Fb p).mul (bm_Fb q)),
      ← toH_smul _ ((BM.const 1).sub ((bm_Fb p).mul (bm_Fb q)))]
    congr 1
    funext ω
    ring
  rw [e]
  exact (continuous_const.sub
    ((continuous_pairH h).comp (f := fun q : E3 => (p, q)) (by fun_prop))).const_smul (1 / 2 : ℝ)

theorem toH_gadget_sum (x u v : Fin 3 × Bool × Bool → E3) :
    toH P (fun ω => ∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x g) (u g) (v g)) =
      ∑ g, (-(1 / 2 : ℝ)) • toH P (fun ω => six (fun y => Fb P y ω) (x g) (u g) (v g)) := by
  rw [toH_sum _ fun g _ => (bm_six (fun y => bm_Fb (P := P) y) _ _ _).const_mul _]
  exact Finset.sum_congr rfl fun g _ => toH_smul _ (bm_six (fun y => bm_Fb (P := P) y) _ _ _)

/-! ### The parity inequality -/

/-- **Step 5 of Theorem 12.**  For every fixed unit square `(p; A, B)`, almost surely
`(1 - F_p²) / 12 ≤ -∑_{i<j} F_i F_j`, the sum being over the pairs of corners. -/
theorem ae_parity_base (h : IsRadialLaw P ν) {p A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : ⟪A, B⟫_ℝ = 0) :
    ∀ᵐ ω ∂P, (1 - Fb P p ω ^ 2) / 12 ≤ -six (fun y => Fb P y ω) p A B := by
  obtain ⟨E, hEc, hE⟩ := exists_pair_identity h
  have hgad : ∀ n : ℕ, ∃ (d : E3) (x u v : Fin 3 × Bool × Bool → E3),
      d ≠ 0 ∧ ‖d‖ < 1 / ((n : ℝ) + 1) ∧ d ∉ E ∧
      (∀ g, ‖u g‖ = 1 ∧ ‖v g‖ = 1 ∧ ⟪u g, v g⟫_ℝ = 0) ∧
      (∀ g, ‖x g - p‖ < 1 / ((n : ℝ) + 1) ∧ ‖u g - A‖ < 1 / ((n : ℝ) + 1) ∧
        ‖v g - B‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ g, u g ∉ E ∧ v g ∉ E ∧ u g + v g ∉ E ∧ u g - v g ∉ E) ∧
      ∀ col : E3 → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d) :=
    fun n => lemma11 hA hB hAB p hEc (by positivity)
  choose d x u v _ hdn hdE hunit hclose hgen hpar using hgad
  have hn : ∀ n, ∀ᵐ ω ∂P, (1 - Fb P p ω * Fb P (p + d n) ω) / 2 ≤
      ∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x n g) (u n g) (v n g) :=
    fun n => gadget_test h hE (hdE n) (hunit n) (hgen n) (hpar n)
  have bX : ∀ q : E3, BM (fun ω => (1 - Fb P p ω * Fb P q ω) / 2) := fun q =>
    bm_of_mem_polyF (polyF_div_const (polyF_sub (polyF_const 1)
      (polyF_mul (Fb_mem_polyF p) (Fb_mem_polyF q))) 2)
  have bY : ∀ x' u' v' : Fin 3 × Bool × Bool → E3,
      BM (fun ω => ∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x' g) (u' g) (v' g)) :=
    fun x' u' v' => bm_of_mem_polyF
      (polyF_sum _ fun g _ => polyF_const_mul _ (six_mem_polyF _ _ _))
  -- the gadgets converge to the square
  have hdt : Tendsto (fun n => p + d n) atTop (𝓝 p) := by
    have h0 : Tendsto d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hdn n).le) (tendsto_const_div_nat 1))
    simpa using tendsto_const_nhds.add h0
  have hpt : ∀ g, Tendsto (fun n => (x n g, u n g, v n g)) atTop (𝓝 (p, A, B)) := fun g => by
    have h1 : Tendsto (fun n => x n g) atTop (𝓝 p) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hclose n g).1.le)
        (tendsto_const_div_nat 1))
    have h2 : Tendsto (fun n => u n g) atTop (𝓝 A) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hclose n g).2.1.le)
        (tendsto_const_div_nat 1))
    have h3 : Tendsto (fun n => v n g) atTop (𝓝 B) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hclose n g).2.2.le)
        (tendsto_const_div_nat 1))
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)
  -- both sides converge in `L²`
  have hX : Tendsto (fun n => toH P (fun ω => (1 - Fb P p ω * Fb P (p + d n) ω) / 2)) atTop
      (𝓝 (toH P (fun ω => (1 - Fb P p ω * Fb P p ω) / 2))) :=
    Tendsto.comp (f := fun n => p + d n)
      (g := fun q : E3 => toH P (fun ω => (1 - Fb P p ω * Fb P q ω) / 2))
      ((continuous_toH_endpoint h p).tendsto p) hdt
  have hY : Tendsto (fun n => toH P (fun ω => ∑ g, -(1 / 2 : ℝ) *
        six (fun y => Fb P y ω) (x n g) (u n g) (v n g))) atTop
      (𝓝 (toH P (fun ω => ∑ _g : Fin 3 × Bool × Bool, -(1 / 2 : ℝ) *
        six (fun y => Fb P y ω) p A B))) := by
    rw [toH_gadget_sum (fun _ => p) (fun _ => A) (fun _ => B)]
    refine Tendsto.congr (fun n => (toH_gadget_sum (x n) (u n) (v n)).symm) ?_
    have hg : ∀ g, Tendsto (fun n => toH P (fun ω =>
        six (fun y => Fb P y ω) (x n g) (u n g) (v n g))) atTop
        (𝓝 (toH P (fun ω => six (fun y => Fb P y ω) p A B))) := fun g =>
      Tendsto.comp (f := fun n => (x n g, u n g, v n g))
        (g := fun t : E3 × E3 × E3 => toH P (fun ω => six (fun y => Fb P y ω) t.1 t.2.1 t.2.2))
        ((continuous_toH_six h).tendsto (p, A, B)) (hpt g)
    exact tendsto_finsetSum _ fun g _ => (hg g).const_smul _
  have hle : ∀ n, toH P (fun ω => (1 - Fb P p ω * Fb P (p + d n) ω) / 2) ≤
      toH P (fun ω => ∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x n g) (u n g) (v n g)) :=
    fun n => toH_le_toH_of_ae (bX _) (bY _ _ _) (hn n)
  have hlim := le_of_tendsto_of_tendsto' hX hY hle
  have hae := ae_le_of_toH_le (bX p) (bY (fun _ => p) (fun _ => A) (fun _ => B)) hlim
  filter_upwards [hae] with ω hω
  have hs : ∑ _g : Fin 3 × Bool × Bool, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) p A B =
      -6 * six (fun y => Fb P y ω) p A B := by
    rw [Finset.sum_const, Finset.card_univ, card_gadget_index]
    simp
    ring
  rw [hs] at hω
  have hsq : Fb P p ω ^ 2 = Fb P p ω * Fb P p ω := sq _
  linarith

/-! ### The same square based at its other corners -/

theorem six_flip_u (f : E3 → ℝ) (p A B : E3) : six f (p + A) (-A) B = six f p A B := by
  have e1 : p + A + -A = p := by abel
  simp only [six, e1]
  ring

theorem six_flip_v (f : E3 → ℝ) (p A B : E3) : six f (p + B) A (-B) = six f p A B := by
  have e1 : p + B + A = p + A + B := by abel
  have e2 : p + B + -B = p := by abel
  have e3 : p + A + B + -B = p + A := by abel
  simp only [six, e1, e2, e3]
  ring

theorem six_flip_uv (f : E3 → ℝ) (p A B : E3) : six f (p + A + B) (-A) (-B) = six f p A B := by
  have e1 : p + A + B + -A = p + B := by abel
  have e2 : p + A + B + -B = p + A := by abel
  have e3 : p + B + -B = p := by abel
  simp only [six, e1, e2, e3]
  ring

/-- **Step 6 of Theorem 12.**  For every fixed unit square, almost surely the colouring by
the sign of the continuous part is not monochromatic on it. -/
theorem ae_not_mono_sign (h : IsRadialLaw P ν) {p A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : ⟪A, B⟫_ℝ = 0) : ∀ᵐ ω ∂P, ¬Mono (fun y => decide (0 ≤ Fb P y ω)) p A B := by
  have hnA : ‖-A‖ = 1 := by rw [norm_neg]; exact hA
  have hnB : ‖-B‖ = 1 := by rw [norm_neg]; exact hB
  have h0 := ae_parity_base h (p := p) hA hB hAB
  have h1 := ae_parity_base h (p := p + A) hnA hB (by rw [inner_neg_left, hAB, neg_zero])
  have h2 := ae_parity_base h (p := p + B) hA hnB (by rw [inner_neg_right, hAB, neg_zero])
  have h3 := ae_parity_base h (p := p + A + B) hnA hnB
    (by rw [inner_neg_left, inner_neg_right, hAB]; simp)
  filter_upwards [h0, h1, h2, h3] with ω k0 k1 k2 k3
  rw [six_flip_u] at k1
  rw [six_flip_v] at k2
  rw [six_flip_uv] at k3
  have hF : ∀ i, |(![Fb P p ω, Fb P (p + A) ω, Fb P (p + B) ω, Fb P (p + A + B) ω] :
      Fin 4 → ℝ) i| ≤ 1 := by
    intro i
    fin_cases i <;> exact abs_Fb_le _ _
  have hps : pairSum ![Fb P p ω, Fb P (p + A) ω, Fb P (p + B) ω, Fb P (p + A + B) ω] =
      six (fun y => Fb P y ω) p A B := by
    simp [pairSum, six]
  have hpar : ∀ q, (1 - (![Fb P p ω, Fb P (p + A) ω, Fb P (p + B) ω, Fb P (p + A + B) ω] :
      Fin 4 → ℝ) q ^ 2) / 12 ≤
      -pairSum ![Fb P p ω, Fb P (p + A) ω, Fb P (p + B) ω, Fb P (p + A + B) ω] := by
    intro q
    rw [hps]
    fin_cases q
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  obtain ⟨i, j, hij⟩ := sign_colouring_not_mono hF hpar
  intro hmono
  obtain ⟨m1, m2, m3⟩ := hmono
  have hc : ∀ i, decide (0 ≤ (![Fb P p ω, Fb P (p + A) ω, Fb P (p + B) ω,
      Fb P (p + A + B) ω] : Fin 4 → ℝ) i) = decide (0 ≤ Fb P p ω) := by
    intro i
    fin_cases i
    · rfl
    · exact m1
    · exact m2
    · exact m3
  exact hij ((hc i).trans (hc j).symm)

end UnitSquare
