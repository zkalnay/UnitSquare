module

public import UnitSquare.WeakLimit
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Proposition 8: pair correlations of an avoiding colouring

`RotationAveraging` is the rotation-averaging theorem of Hoff, Hu and Liu (Lemma 7 of the
paper) in a form for laws of colourings of all of `ℝ³`.  It is a hypothesis in this file; it
is derived in `Lemma7.lean` from Lemma 7 as stated in the paper (`rotationAveraging_of_lemma7`).

`algLaws_of_rotationAveraging : RotationAveraging → AlgLaws` is Proposition 8:

* **Step 1** (`exists_invariant_avoidLaw`, in `InvariantLaw.lean`): an avoiding colouring gives
  an invariant law `μ` of avoiding colourings.
* **Step 2** (`exists_mem_corrSet_closure_radSet`): for finitely many pairs of distinct
  algebraic points, the compact convex set `corrSet` of pair-correlation vectors of avoiding
  laws meets the closure of the convex set `radSet` of radial vectors
  `(∫ sinc(t |p_l - q_l|) dν(t))_l`.  Otherwise a linear functional separates them strictly;
  for every linear isometry `R` the pullback of `μ` under `R` is an avoiding law whose
  correlation at a pair is `C(R (q_l - p_l))`, so `RotationAveraging` produces a radial vector
  on the wrong side.
* **Step 3**: the radial vectors approximating a point of `corrSet` for larger and larger
  finite sets of pairs have a weak limit `ν` (`exists_weak_limit`), and the mixture of the
  corresponding avoiding laws along the same ultrafilter has the correlations
  `∫ sinc(t |x - y|) dν(t)` at all pairs of distinct algebraic points.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-- **The rotation-averaging theorem** in the form used in the proof of Proposition 8, for
laws of colourings of all of `ℝ³` and the spin as the only observable.

Let `μ` be a law of random colourings of `ℝ³` invariant under translations and under rotations
about the third axis, and `C(z) = E_μ[s_0 s_z]`.  If `∑_l β_l C(R z_l) ≤ M` for nonzero
algebraic points `z_l` and all linear isometries `R` preserving the algebraic points, then
there is a measure `ν` on `[0, ∞)` of mass at most `1` with
`∑_l β_l ∫ sinc(t |z_l|) dν(t) ≤ M`.

This follows from Lemma 7 of the paper (`Lemma7`, the theorem of Hoff, Hu and Liu) by
restricting colourings to `K³`, `K = ℝ ∩ ℚ̄`: see `rotationAveraging_of_lemma7` in
`Lemma7.lean`.  The restriction of `μ` is invariant under the group `G` of Lemma 7 and has the
same correlations at algebraic points; the isometries with determinant `1` preserving the
algebraic points are the elements of `SO(3, K)`; and `ν` is the part on `[0, ∞)` of the
probability measure on `[0, ∞]` given by Lemma 7 (the kernels vanish at `∞` because
`z_l ≠ 0`). -/
def RotationAveraging : Prop :=
  ∀ μ : Measure (E3 → Bool), IsProbabilityMeasure μ →
    (∀ a : E3, μ.map (shift a) = μ) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → μ.map (pullC (rotZ a b)) = μ) →
    ∀ (N : ℕ) (z : Fin N → E3) (β : Fin N → ℝ) (M : ℝ),
      (∀ l, IsAlgPt (z l)) → (∀ l, z l ≠ 0) →
      (∀ R : E3 →ₗᵢ[ℝ] E3, (∀ x, IsAlgPt x → IsAlgPt (R x)) →
        ∑ l, β l * ∫ ω, spin (ω 0) * spin (ω (R (z l))) ∂μ ≤ M) →
      ∃ ν : Measure ℝ, ν (Set.Iio 0) = 0 ∧ ν Set.univ ≤ 1 ∧
        ∑ l, β l * ∫ t, Real.sinc (t * ‖z l‖) ∂ν ≤ M

theorem isAlgPt_sub {x y : E3} (hx : IsAlgPt x) (hy : IsAlgPt y) : IsAlgPt (x - y) := fun i => by
  have h : IsAlgebraic ℚ (x i - y i) := IsAlgebraic.sub (hx i) (hy i)
  exact h

theorem integrable_sinc_mul (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ℝ) :
    Integrable (fun t => Real.sinc (t * h)) ν :=
  Integrable.of_bound
    (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).aestronglyMeasurable 1
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _)

/-! ### The two convex sets -/

section Sets

variable {N : ℕ} (p q : Fin N → E3)

/-- The pair-correlation vectors of the laws avoiding every unit square. -/
def corrSet : Set (Fin N → ℝ) :=
  {m | ∃ P : Measure (E3 → Bool), IsAvoidLaw P ∧ ∀ l, dis P (p l) (q l) = (1 - m l) / 2}

/-- The radial vectors `(∫ sinc(t |p_l - q_l|) dν(t))_l`. -/
def radSet : Set (Fin N → ℝ) :=
  {m | ∃ ν : Measure ℝ, ν (Set.Iio 0) = 0 ∧ ν Set.univ ≤ 1 ∧
    ∀ l, m l = ∫ t, Real.sinc (t * dist (p l) (q l)) ∂ν}

theorem convex_corrSet : Convex ℝ (corrSet p q) := by
  rw [convex_iff_forall_pos]
  rintro m₁ ⟨P₁, hP₁, h₁⟩ m₂ ⟨P₂, hP₂, h₂⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  obtain ⟨P, hP, hdis, -⟩ := exists_avoidLaw_mixture (isMean_two ha.le ha1)
    (fun i : Bool => cond i P₁ P₂) (fun i => by
      cases i
      · exact hP₂
      · exact hP₁)
  refine ⟨P, hP, fun l => ?_⟩
  rw [hdis]
  show a * dis P₁ (p l) (q l) + (1 - a) * dis P₂ (p l) (q l) = _
  rw [h₁ l, h₂ l]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  rw [hb']
  ring

theorem isClosed_corrSet : IsClosed (corrSet p q) := by
  refine IsSeqClosed.isClosed fun m m' hm hlim => ?_
  choose P hP hd using hm
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨P', hP', hdis, -⟩ := exists_avoidLaw_mixture (isMean_umean 𝒰) P hP
  refine ⟨P', hP', fun l => ?_⟩
  rw [hdis]
  refine umean_eq_of_tendsto (Tendsto.mono_left ?_ (Ultrafilter.of_le atTop))
  simp only [hd]
  have hl : Tendsto (fun n => m n l) atTop (𝓝 (m' l)) := (tendsto_pi_nhds.mp hlim) l
  exact (tendsto_const_nhds.sub hl).div_const 2

theorem isCompact_corrSet : IsCompact (corrSet p q) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isClosed_corrSet p q) ?_
  rintro m ⟨P, hP, h⟩ l -
  have := hP.isProbabilityMeasure
  have h1 := dis_nonneg P (p l) (q l)
  have h2 := dis_le_one P (p l) (q l)
  rw [h l] at h1 h2
  constructor <;> linarith

theorem convex_radSet : Convex ℝ (radSet p q) := by
  rw [convex_iff_forall_pos]
  rintro m₁ ⟨ν₁, h01, h11, e1⟩ m₂ ⟨ν₂, h02, h12, e2⟩ a b ha hb hab
  have f1 : IsFiniteMeasure ν₁ := ⟨lt_of_le_of_lt h11 ENNReal.one_lt_top⟩
  have f2 : IsFiniteMeasure ν₂ := ⟨lt_of_le_of_lt h12 ENNReal.one_lt_top⟩
  refine ⟨ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂, ?_, ?_, fun l => ?_⟩
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h01,
      h02, mul_zero, add_zero]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ENNReal.ofReal a * ν₁ Set.univ + ENNReal.ofReal b * ν₂ Set.univ
        ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by gcongr
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
  · rw [integral_add_measure ((integrable_sinc_mul ν₁ _).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_sinc_mul ν₂ _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb.le, ← e1 l, ← e2 l]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Proposition 8, Step 2.**  The pair-correlation vectors of avoiding laws meet the closure
of the radial vectors. -/
theorem exists_mem_corrSet_closure_radSet (hRA : RotationAveraging)
    {μ : Measure (E3 → Bool)} (hμ : IsAvoidLaw μ) (hsh : ∀ s : E3, μ.map (shift s) = μ)
    (hrot : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → μ.map (pullC (rotZ a b)) = μ)
    (hp : ∀ l, IsAlgPt (p l)) (hq : ∀ l, IsAlgPt (q l)) (hpq : ∀ l, p l ≠ q l) :
    (corrSet p q ∩ closure (radSet p q)).Nonempty := by
  by_contra hne
  have hdisj : Disjoint (corrSet p q) (closure (radSet p q)) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed (convex_corrSet p q)
    (isCompact_corrSet p q) (convex_radSet p q).closure isClosed_closure hdisj
  have := hμ.isProbabilityMeasure
  obtain ⟨β, hβ⟩ : ∃ β : Fin N → ℝ, β = fun l => f (fun j => if l = j then 1 else 0) := ⟨_, rfl⟩
  have hf : ∀ m : Fin N → ℝ, f m = ∑ l, β l * m l := fun m => by
    have h := LinearMap.pi_apply_eq_sum_univ (f : (Fin N → ℝ) →ₗ[ℝ] ℝ) m
    simp only [smul_eq_mul] at h
    rw [hβ]
    refine Eq.trans h (Finset.sum_congr rfl fun l _ => ?_)
    exact mul_comm _ _
  have hprem : ∀ R : E3 →ₗᵢ[ℝ] E3, (∀ x, IsAlgPt x → IsAlgPt (R x)) →
      ∑ l, β l * ∫ ω, spin (ω 0) * spin (ω (R (q l - p l))) ∂μ ≤ u := by
    intro R _
    have hmem : (fun l => 1 - 2 * dis (μ.map (pullC R)) (p l) (q l)) ∈ corrSet p q :=
      ⟨μ.map (pullC R), hμ.map_pullC R, fun l => by ring⟩
    have h1 := hfu _ hmem
    rw [hf] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) h1.le
    rw [integral_spin_mul, dis_map_pullC, dis_of_shift_invariant hsh, ← map_sub]
    rfl
  obtain ⟨ν, hν0, hν1, hν⟩ := hRA μ inferInstance hsh hrot N (fun l => q l - p l) β u
    (fun l => isAlgPt_sub (hq l) (hp l)) (fun l => sub_ne_zero.mpr (hpq l).symm) hprem
  have hmem : (fun l => ∫ t, Real.sinc (t * dist (p l) (q l)) ∂ν) ∈ closure (radSet p q) :=
    subset_closure ⟨ν, hν0, hν1, fun l => rfl⟩
  have h2 := hfv _ hmem
  rw [hf] at h2
  have e : ∑ l, β l * ∫ t, Real.sinc (t * ‖q l - p l‖) ∂ν =
      ∑ l, β l * ∫ t, Real.sinc (t * dist (p l) (q l)) ∂ν :=
    Finset.sum_congr rfl fun l _ => by rw [dist_eq_norm, norm_sub_rev]
  rw [e] at hν
  linarith

end Sets

/-! ### Proposition 8 -/

/-- A pair of distinct points with algebraic coordinates. -/
def AlgPair : Type := {g : E3 × E3 // IsAlgPt g.1 ∧ IsAlgPt g.2 ∧ g.1 ≠ g.2}

/-- **Proposition 8**, given the rotation-averaging theorem. -/
theorem algLaws_of_rotationAveraging (hRA : RotationAveraging) : AlgLaws := by
  classical
  rintro ⟨c, hc⟩
  obtain ⟨μ, hμ, hsh, hrot⟩ := exists_invariant_avoidLaw hc
  -- an avoiding law and an approximating radial vector for finitely many pairs
  have step : ∀ i : Finset AlgPair × ℕ, ∃ (P : Measure (E3 → Bool)) (ν : Measure ℝ),
      IsAvoidLaw P ∧ ν (Set.Iio 0) = 0 ∧ ν Set.univ ≤ 1 ∧
      ∀ g ∈ i.1, |(1 - 2 * dis P g.1.1 g.1.2) - ∫ t, Real.sinc (t * dist g.1.1 g.1.2) ∂ν| <
        1 / ((i.2 : ℝ) + 1) := by
    rintro ⟨S, k⟩
    obtain ⟨e, he⟩ : ∃ e : S ≃ Fin S.card, e = S.equivFin := ⟨_, rfl⟩
    obtain ⟨m, ⟨P, hP, hdis⟩, hcl⟩ := exists_mem_corrSet_closure_radSet
      (fun l => (e.symm l).1.1.1) (fun l => (e.symm l).1.1.2) hRA hμ hsh hrot
      (fun l => (e.symm l).1.2.1) (fun l => (e.symm l).1.2.2.1) (fun l => (e.symm l).1.2.2.2)
    obtain ⟨y, ⟨ν, hν0, hν1, hy⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hcl (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨P, ν, hP, hν0, hν1, fun g hg => ?_⟩
    have hgl : e.symm (e ⟨g, hg⟩) = ⟨g, hg⟩ := Equiv.symm_apply_apply e _
    have h1 := hdis (e ⟨g, hg⟩)
    have h2 := hy (e ⟨g, hg⟩)
    simp only [hgl] at h1 h2
    have h3 : |m (e ⟨g, hg⟩) - y (e ⟨g, hg⟩)| < 1 / ((k : ℝ) + 1) :=
      lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist m y _) hdist
    rw [h1, ← h2]
    have h4 : 1 - 2 * ((1 - m (e ⟨g, hg⟩)) / 2) = m (e ⟨g, hg⟩) := by ring
    rw [h4]
    exact h3
  choose P ν hP hν0 hν1 happ using step
  let 𝒰 : Ultrafilter (Finset AlgPair × ℕ) := Ultrafilter.of atTop
  obtain ⟨ν', hν'0, hν'1, hlim⟩ := exists_weak_limit 𝒰 ν hν0 hν1
  obtain ⟨P', hP', hdis', -⟩ := exists_avoidLaw_mixture (isMean_umean 𝒰) P hP
  have hprob := hP'.isProbabilityMeasure
  -- the correlations at pairs of distinct algebraic points
  have hcorr : ∀ x y : E3, IsAlgPt x → IsAlgPt y → x ≠ y →
      dis P' x y = (1 - ∫ t, Real.sinc (t * dist x y) ∂ν') / 2 := by
    intro x y hx hy hxy
    rw [hdis']
    refine umean_eq_of_tendsto ?_
    have h1 := hlim (dist x y) (dist_pos.mpr hxy)
    have h2 : Tendsto (fun i => (1 - 2 * dis (P i) x y) -
        ∫ t, Real.sinc (t * dist x y) ∂(ν i)) 𝒰 (𝓝 0) := by
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop
        (({⟨(x, y), hx, hy, hxy⟩} : Finset AlgPair), k₀)] with i hi
      rw [Real.dist_eq, sub_zero]
      have h3 := happ i ⟨(x, y), hx, hy, hxy⟩ (hi.1 (mem_singleton_self _))
      have h4 : (1 : ℝ) / ((i.2 : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by
        have hk : (k₀ : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hi.2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact lt_of_lt_of_le h3 (h4.trans hk₀.le)
    have h5 := h2.add h1
    rw [zero_add] at h5
    have h6 := (tendsto_const_nhds (x := (1 : ℝ))).sub h5 |>.div_const 2
    refine h6.congr fun i => ?_
    ring
  refine ⟨ν', hν'0, hν'1, fun J hJ => ⟨P', hprob, ?_, ?_⟩⟩
  · intro x u v _ _ _ _ hu hv huv
    refine (measure_eq_zero_iff_ae_notMem (s := {ω : E3 → Bool | Mono ω x u v})).mp ?_
    have h0 := hP'.mono_null x u v hu hv huv
    rw [measureReal_def] at h0
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  · intro x hx y hy hxy
    rw [integral_spin_mul]
    show 1 - 2 * dis P' x y = _
    rw [hcorr x y (hJ x hx) (hJ y hy) hxy]
    ring

/-- **Proposition 10**, given the rotation-averaging theorem and algebraic realizations (the
latter are proved in `Realization.lean`). -/
theorem stationaryLaw_of_rotationAveraging (hRA : RotationAveraging)
    (hR : AlgebraicRealization) : StationaryLaw :=
  stationaryLaw_of_algLaws (algLaws_of_rotationAveraging hRA) hR

end UnitSquare
