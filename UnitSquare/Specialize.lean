module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algebraic points near a real point, with the same polynomial relations

`exists_algebraic_approx`: for every real point `x ∈ ℝⁿ` and every `ε > 0` there is a point
`x'` with real algebraic coordinates, within `ε` of `x` in every coordinate, such that every
polynomial with rational coefficients vanishing at `x` vanishes at `x'`.

This is the instance of the transfer principle for real closed fields used in the paper (in
Lemma 6 and in Step 1 of Proposition 10).  It is proved here directly, without quantifier
elimination, by induction on `n`.  Write the point as `(y, x)`.

* If `y` satisfies no nontrivial polynomial equation over `ℚ[x]`, every relation of `(y, x)` is
  a polynomial in `y` whose coefficients are relations of `x`; any algebraic point `x'` with
  the relations of `x` and any rational `y'` near `y` will do.
* Otherwise let `M` be a polynomial of least degree in `Y` with `M(x, y) = 0` and
  `M(x, Y) ≠ 0`.  Its leading coefficient does not vanish at `x`, and `y` is a simple root of
  `M(x, Y)`, as the derivative has smaller degree.  So `M(x, Y)` changes sign at `y`, and for
  `x'` near `x` the polynomial `M(x', Y)` has a root `y'` near `y`.  By pseudo-division by `M`
  every relation of `(y, x)` is, up to a power of the leading coefficient, a multiple of `M`
  plus a polynomial of smaller degree whose coefficients are relations of `x`.  Hence the
  relations of `(y, x)` hold at `(y', x')` once `x'` has the relations of `x`.
-/

@[expose] public section

open Polynomial Filter Topology

namespace UnitSquare

/-! ### Pseudo-division -/

theorem natDegree_lt_of_coeff_eq_zero {R : Type*} [Semiring R] {p : R[X]} {d : ℕ} (hd : 0 < d)
    (h1 : p.natDegree ≤ d) (h2 : p.coeff d = 0) : p.natDegree < d := by
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have h3 : p.leadingCoeff = 0 := by rw [leadingCoeff, h, h2]
    rw [leadingCoeff_eq_zero] at h3
    rw [h3, natDegree_zero] at h
    omega

/-- Pseudo-division by a polynomial of positive degree over a commutative ring. -/
theorem exists_pseudo_div {R : Type*} [CommRing R] (M : R[X]) (hM : 0 < M.natDegree) (P : R[X]) :
    ∃ (k : ℕ) (Q Rm : R[X]),
      C (M.leadingCoeff ^ k) * P = M * Q + Rm ∧ Rm.natDegree < M.natDegree := by
  suffices h : ∀ d : ℕ, ∀ P : R[X], P.natDegree = d → ∃ (k : ℕ) (Q Rm : R[X]),
      C (M.leadingCoeff ^ k) * P = M * Q + Rm ∧ Rm.natDegree < M.natDegree from h _ P rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hd
    by_cases hlt : P.natDegree < M.natDegree
    · exact ⟨0, 0, P, by simp, hlt⟩
    · have hle : M.natDegree ≤ P.natDegree := not_lt.mp hlt
      obtain ⟨P₁, hP₁⟩ : ∃ P₁ : R[X], P₁ =
          C M.leadingCoeff * P - C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M :=
        ⟨_, rfl⟩
      have h1 : P₁.natDegree < P.natDegree := by
        refine natDegree_lt_of_coeff_eq_zero (lt_of_lt_of_le hM hle) ?_ ?_
        · rw [hP₁]
          refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
          refine natDegree_mul_le.trans ?_
          have := natDegree_C_mul_X_pow_le P.leadingCoeff (P.natDegree - M.natDegree)
          omega
        · rw [hP₁, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
            ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hle, coeff_natDegree, coeff_natDegree]
          ring
      obtain ⟨k, Q, Rm, hk, hR⟩ := ih P₁.natDegree (hd ▸ h1) P₁ rfl
      refine ⟨k + 1,
        Q + C (M.leadingCoeff ^ k * P.leadingCoeff) * X ^ (P.natDegree - M.natDegree), Rm, ?_, hR⟩
      have e : C M.leadingCoeff * P =
          P₁ + C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M := by
        rw [hP₁]
        ring
      calc C (M.leadingCoeff ^ (k + 1)) * P
          = C (M.leadingCoeff ^ k) * (C M.leadingCoeff * P) := by
            rw [pow_succ, C_mul]
            ring
        _ = C (M.leadingCoeff ^ k) * P₁ + C (M.leadingCoeff ^ k) *
              (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M) := by
            rw [e]
            ring
        _ = M * (Q + C (M.leadingCoeff ^ k * P.leadingCoeff) *
              X ^ (P.natDegree - M.natDegree)) + Rm := by
            rw [hk, C_mul]
            ring

/-! ### Sign change at a simple real root -/

theorem exists_sign_change {m : ℝ[X]} {y : ℝ} (h0 : m.eval y = 0)
    (h1 : (derivative m).eval y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ m.eval (y - η) * m.eval (y + η) < 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ[X], (X - C y) * g = m :=
    ⟨m /ₘ (X - C y), mul_divByMonic_eq_iff_isRoot.mpr h0⟩
  have hgy : g.eval y ≠ 0 := by
    have e : (derivative m).eval y = g.eval y := by
      rw [← hg, derivative_mul]
      simp
    rwa [e] at h1
  have hc : Continuous fun t : ℝ => g.eval t * g.eval y := g.continuous.mul continuous_const
  have hpos : ∀ᶠ t in 𝓝 y, 0 < g.eval t * g.eval y :=
    (hc.tendsto y).eventually (lt_mem_nhds (mul_self_pos.mpr hgy))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hpos
  have hη : 0 < min δ ε / 2 := by
    have := lt_min hδ hε
    linarith
  refine ⟨min δ ε / 2, hη, ?_, ?_⟩
  · have := min_le_right δ ε
    linarith
  · have hηδ : min δ ε / 2 < δ := by
      have := min_le_left δ ε
      linarith
    have g1 : 0 < g.eval (y - min δ ε / 2) * g.eval y :=
      hδ' (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hηδ)
    have g2 : 0 < g.eval (y + min δ ε / 2) * g.eval y :=
      hδ' (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; exact hηδ)
    have g3 : 0 < g.eval (y - min δ ε / 2) * g.eval (y + min δ ε / 2) := by
      by_contra hneg
      have h4 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (sq_nonneg (g.eval y))
      nlinarith [mul_pos g1 g2]
    rw [← hg]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    nlinarith [mul_pos (mul_pos hη hη) g3]

/-! ### Evaluation of rational polynomials at real points -/

/-- Evaluation of a polynomial with rational coefficients at a real point. -/
noncomputable def evq {n : ℕ} (x : Fin n → ℝ) : MvPolynomial (Fin n) ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

@[simp] theorem evq_X {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    evq x (MvPolynomial.X i) = x i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem evq_C {n : ℕ} (x : Fin n → ℝ) (r : ℚ) :
    evq x (MvPolynomial.C r) = algebraMap ℚ ℝ r :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem continuous_evq {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    Continuous fun x : Fin n → ℝ => evq x p := by
  have h : ∀ x : Fin n → ℝ,
      evq x p = MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) p) :=
    fun x => MvPolynomial.eval₂_eq_eval_map _ x p
  simp only [h]
  exact MvPolynomial.continuous_eval _

theorem continuous_eval₂_evq {n : ℕ} (M : (MvPolynomial (Fin n) ℚ)[X]) (t : ℝ) :
    Continuous fun x : Fin n → ℝ => M.eval₂ (evq x) t := by
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => (continuous_evq _).mul continuous_const

/-- Splitting off the first variable. -/
theorem evq_cons {n : ℕ} (x : Fin n → ℝ) (y : ℝ) (P : MvPolynomial (Fin (n + 1)) ℚ) :
    evq (Fin.cons y x : Fin (n + 1) → ℝ) P =
      (MvPolynomial.finSuccEquiv ℚ n P).eval₂ (evq x) y := by
  have h : evq (Fin.cons y x : Fin (n + 1) → ℝ) =
      (eval₂RingHom (evq x) y).comp
        (MvPolynomial.finSuccEquiv ℚ n :
          MvPolynomial (Fin (n + 1)) ℚ →+* (MvPolynomial (Fin n) ℚ)[X]) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.finSuccEquiv_apply, evq_C]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  rw [h]
  rfl

theorem map_eq_zero_of_imp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    {f : R →+* S} {g : R →+* T} (h : ∀ r, f r = 0 → g r = 0) {P : R[X]}
    (hP : P.map f = 0) : P.map g = 0 := by
  ext k
  rw [coeff_map, coeff_zero]
  apply h
  rw [← coeff_map, hP, coeff_zero]

/-! ### Algebraicity -/

theorem evq_mem_algebraicClosure {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    (p : MvPolynomial (Fin n) ℚ) : evq x p ∈ algebraicClosure ℚ ℝ := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [evq_C]
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap r)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, evq_X]
    exact mul_mem hp (mem_algebraicClosure_iff.mpr (hx i))

/-- A root of a nonzero polynomial whose coefficients are polynomials in real algebraic numbers
is algebraic. -/
theorem isAlgebraic_of_root {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    {M : (MvPolynomial (Fin n) ℚ)[X]} (hM : M.map (evq x) ≠ 0) {y : ℝ}
    (h : M.eval₂ (evq x) y = 0) : IsAlgebraic ℚ y := by
  let f : MvPolynomial (Fin n) ℚ →+* algebraicClosure ℚ ℝ :=
    (evq x).codRestrict (algebraicClosure ℚ ℝ) (evq_mem_algebraicClosure hx)
  have hf : (algebraMap (algebraicClosure ℚ ℝ) ℝ).comp f = evq x := RingHom.ext fun p => rfl
  have hmap : (M.map f).map (algebraMap (algebraicClosure ℚ ℝ) ℝ) = M.map (evq x) := by
    rw [Polynomial.map_map, hf]
  have halg : IsAlgebraic (algebraicClosure ℚ ℝ) y := by
    refine ⟨M.map f, fun h0 => hM ?_, ?_⟩
    · rw [← hmap, h0, Polynomial.map_zero]
    · rw [aeval_def, eval₂_eq_eval_map, hmap, ← eval₂_eq_eval_map, h]
  exact halg.restrictScalars ℚ

/-! ### The induction step -/

theorem exists_algebraic_step {n : ℕ}
    (ih : ∀ (x : Fin n → ℝ) (ε : ℝ), 0 < ε → ∃ x' : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x' i)) ∧
      (∀ i, |x' i - x i| < ε) ∧ ∀ P : MvPolynomial (Fin n) ℚ, evq x P = 0 → evq x' P = 0)
    (x : Fin n → ℝ) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y' : ℝ) (x' : Fin n → ℝ), IsAlgebraic ℚ y' ∧ (∀ i, IsAlgebraic ℚ (x' i)) ∧
      |y' - y| < ε ∧ (∀ i, |x' i - x i| < ε) ∧
      ∀ P : (MvPolynomial (Fin n) ℚ)[X], P.eval₂ (evq x) y = 0 → P.eval₂ (evq x') y' = 0 := by
  classical
  by_cases hS : ∃ d : ℕ, ∃ P : (MvPolynomial (Fin n) ℚ)[X],
      P.eval₂ (evq x) y = 0 ∧ P.map (evq x) ≠ 0 ∧ P.natDegree = d
  · -- `y` is algebraic over the coordinates of `x`; `M` has least degree
    obtain ⟨M, hM0, hMne, hMdeg⟩ := Nat.find_spec hS
    have hmin : ∀ P : (MvPolynomial (Fin n) ℚ)[X], P.eval₂ (evq x) y = 0 →
        P.natDegree < M.natDegree → P.map (evq x) = 0 := by
      intro P h1 h2
      by_contra h3
      exact Nat.find_min hS (hMdeg ▸ h2) ⟨P, h1, h3, rfl⟩
    -- the leading coefficient does not vanish at `x`
    have ha : evq x M.leadingCoeff ≠ 0 := by
      intro h
      have e1 : M.eraseLead.map (evq x) = M.map (evq x) := by
        have e0 := congrArg (Polynomial.map (evq x)) M.eraseLead_add_C_mul_X_pow
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h, C_0, zero_mul,
          add_zero] at e0
        exact e0
      have e2 : M.eraseLead.eval₂ (evq x) y = 0 := by
        rw [eval₂_eq_eval_map, e1, ← eval₂_eq_eval_map, hM0]
      rcases M.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h3 | h3
      · exact hMne (e1 ▸ hmin _ e2 h3)
      · rw [h3, Polynomial.map_zero] at e1
        exact hMne e1.symm
    have he : 0 < M.natDegree := by
      by_contra h
      have h' : M.natDegree = 0 := by omega
      have hC := eq_C_of_natDegree_eq_zero h'
      rw [hC, eval₂_C] at hM0
      rw [hC, Polynomial.map_C, hM0, C_0] at hMne
      exact hMne rfl
    have hm0 : (M.map (evq x)).eval y = 0 := by
      rw [← eval₂_eq_eval_map]
      exact hM0
    have hmdeg : (M.map (evq x)).natDegree = M.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ ha
    -- `y` is a simple root
    have hder : (derivative (M.map (evq x))).eval y ≠ 0 := by
      intro h
      have h1 : (derivative M).eval₂ (evq x) y = 0 := by
        rw [eval₂_eq_eval_map, ← derivative_map]
        exact h
      have h2 := hmin _ h1 (natDegree_derivative_lt he.ne')
      rw [← derivative_map] at h2
      have h3 := derivative_eq_zero.mp h2
      omega
    obtain ⟨η, hη0, hηε, hsign⟩ := exists_sign_change hm0 hder hε
    have hsign' : M.eval₂ (evq x) (y - η) * M.eval₂ (evq x) (y + η) < 0 := by
      rw [eval₂_eq_eval_map, eval₂_eq_eval_map]
      exact hsign
    -- both properties persist near `x`
    have hopen1 : ∀ᶠ x' in 𝓝 x,
        M.eval₂ (evq x') (y - η) * M.eval₂ (evq x') (y + η) < 0 :=
      (((continuous_eval₂_evq M (y - η)).mul (continuous_eval₂_evq M (y + η))).tendsto
        x).eventually (gt_mem_nhds hsign')
    have hopen2 : ∀ᶠ x' in 𝓝 x, evq x' M.leadingCoeff ≠ 0 :=
      ((continuous_evq M.leadingCoeff).tendsto x).eventually (isOpen_ne.mem_nhds ha)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hopen1.and hopen2)
    obtain ⟨x', hx', hxε, hrel⟩ := ih x (min ε δ) (lt_min hε hδ)
    have hdist : dist x' x < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq]
      exact (hxε i).trans_le (min_le_right _ _)
    obtain ⟨hs, ha'⟩ := hball hdist
    -- a root of `M(x', Y)` near `y`
    obtain ⟨y', hy'mem, hy'0⟩ : ∃ y' ∈ Set.uIcc (y - η) (y + η), M.eval₂ (evq x') y' = 0 := by
      have hc : ContinuousOn (fun t => M.eval₂ (evq x') t) (Set.uIcc (y - η) (y + η)) :=
        (Polynomial.continuous_eval₂ M (evq x')).continuousOn
      have h0 : (0 : ℝ) ∈ Set.uIcc (M.eval₂ (evq x') (y - η)) (M.eval₂ (evq x') (y + η)) := by
        rw [Set.mem_uIcc]
        rcases mul_neg_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2.le, h1.le⟩
        · exact Or.inl ⟨h1.le, h2.le⟩
      exact intermediate_value_uIcc hc h0
    have hy'ε : |y' - y| < ε := by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hy'mem
      rw [abs_lt]
      constructor <;> linarith [hy'mem.1, hy'mem.2]
    have hM' : M.map (evq x') ≠ 0 := by
      intro h
      have h1 := congrArg (fun p : ℝ[X] => p.coeff M.natDegree) h
      simp only [coeff_map, coeff_natDegree, coeff_zero] at h1
      exact ha' h1
    refine ⟨y', x', isAlgebraic_of_root hx' hM' hy'0, hx', hy'ε,
      fun i => (hxε i).trans_le (min_le_left _ _), ?_⟩
    -- the relations
    intro P hP
    obtain ⟨k, Q, Rm, hPD, hRdeg⟩ := exists_pseudo_div M he P
    have hR0 : Rm.eval₂ (evq x) y = 0 := by
      have h := congrArg (eval₂ (evq x) y) hPD
      rw [eval₂_mul, eval₂_add, eval₂_mul, hP, hM0, mul_zero, zero_mul, zero_add] at h
      exact h.symm
    have hR1 : Rm.map (evq x') = 0 := map_eq_zero_of_imp hrel (hmin Rm hR0 hRdeg)
    have h := congrArg (eval₂ (evq x') y') hPD
    rw [eval₂_mul, eval₂_add, eval₂_mul, hy'0, zero_mul, zero_add, eval₂_C,
      eval₂_eq_eval_map (p := Rm), hR1, eval_zero, map_pow] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha')
  · -- `y` is transcendental over the coordinates of `x`
    have hS' : ∀ P : (MvPolynomial (Fin n) ℚ)[X], P.eval₂ (evq x) y = 0 →
        P.map (evq x) = 0 := by
      intro P hP
      by_contra h
      exact hS ⟨_, P, hP, h, rfl⟩
    obtain ⟨x', hx', hxε, hrel⟩ := ih x ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - ε < y + ε by linarith)
    refine ⟨(q : ℝ), x', isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q, hx', ?_, hxε, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith
    · intro P hP
      rw [eval₂_eq_eval_map, map_eq_zero_of_imp hrel (hS' P hP), eval_zero]

/-! ### The theorem -/

/-- **Algebraic points with the same rational relations are dense.**  For a real point `x` and
`ε > 0` there is a point with algebraic coordinates within `ε` of `x` in every coordinate at
which every rational polynomial vanishing at `x` vanishes. -/
theorem exists_algebraic_approx : ∀ (n : ℕ) (x : Fin n → ℝ) (ε : ℝ), 0 < ε →
    ∃ x' : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x' i)) ∧ (∀ i, |x' i - x i| < ε) ∧
      ∀ P : MvPolynomial (Fin n) ℚ, evq x P = 0 → evq x' P = 0 := by
  intro n
  induction n with
  | zero =>
    intro x ε _
    exact ⟨x, fun i => i.elim0, fun i => i.elim0, fun P h => h⟩
  | succ n ih =>
    intro z ε hε
    obtain ⟨y, x, rfl⟩ : ∃ (y : ℝ) (x : Fin n → ℝ), z = Fin.cons y x :=
      ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    obtain ⟨y', x', hy', hx', hyε, hxε, hrel⟩ := exists_algebraic_step ih x y hε
    refine ⟨Fin.cons y' x', fun i => ?_, fun i => ?_, fun P hP => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hy'
      · simpa using hx' j
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hyε
      · simpa using hxε j
    · rw [evq_cons] at hP ⊢
      exact hrel _ hP

end UnitSquare
