module

public import UnitSquare.HaarFrameLaw
public import UnitSquare.SphereConv
public import UnitSquare.Steps
public import UnitSquare.Main
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Lemma 4: no Borel colouring avoids almost every unit square

`lemma4_of_theorem3 : TwoSphereInequality → NoMeasurableAvoider`.

Let `c` be a Borel colouring for which the monochromatic unit squares are a null set of poses.

* **Step 1** (`ae_not_mono_of_avoidsAE`, `ae_not_mono_shift`): for almost every centre `x`
  and almost every Haar frame `p`, the square `(x; p₁, p₂)` and the two squares inscribed in
  the spheres of radius `1` and `√2` about `x` are not monochromatic.
* **Step 2** (`ae_triple`): by Theorem 3, with probability at least `1/5917` the three
  corners `x + p₁`, `x + p₂`, `x + p₁ + p₂` have the same colour.
* **Step 3** (`one_step`): for a translation `h`, the set `S_h = {x : c x ≠ c (x + h)}`
  satisfies `K (S_h - x) ≥ 1/5917` for almost every `x ∈ S_h`, where `K` is the corner measure.
* **Steps 4–5** (`null_of_small`, `exists_diffSet_small`): `K * K` is absolutely continuous,
  and `S_h` has small measure in a ball for small `h` (continuity of translation in `L¹`), so
  `S_h` is null in a smaller ball.
* **Step 6** (`ae_eq_translate`): chaining small translations, `c (x + y) = c x` for almost
  every `x` in the unit ball, for every `y` with `‖y‖ ≤ 2`.  Hence for a fixed frame almost every
  unit square based in the unit ball is monochromatic, a contradiction.

Step 6 differs from the paper, which shows that `c` is almost everywhere constant by a
connectedness argument; chaining translations avoids continuity altogether.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Real ENNReal

namespace UnitSquare

/-! ### Measurability -/

theorem measurableSet_mono {α : Type*} [MeasurableSpace α] {c : E3 → Bool} (hc : Measurable c)
    {f g k : α → E3} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    MeasurableSet {a | Mono c (f a) (g a) (k a)} := by
  have h1 : MeasurableSet {a | c (f a + g a) = c (f a)} :=
    measurableSet_eq_fun (hc.comp (hf.add hg)) (hc.comp hf)
  have h2 : MeasurableSet {a | c (f a + k a) = c (f a)} :=
    measurableSet_eq_fun (hc.comp (hf.add hk)) (hc.comp hf)
  have h3 : MeasurableSet {a | c (f a + g a + k a) = c (f a)} :=
    measurableSet_eq_fun (hc.comp ((hf.add hg).add hk)) (hc.comp hf)
  exact h1.inter (h2.inter h3)

theorem mono_shift_iff (c : E3 → Bool) (x y u v : E3) :
    Mono (fun z => c (x + z)) y u v ↔ Mono c (x + y) u v := by
  simp only [Mono, add_assoc]

/-- The set where the colouring changes under translation by `h`. -/
def diffSet (c : E3 → Bool) (h : E3) : Set E3 := {x | c x ≠ c (x + h)}

theorem measurableSet_diffSet {c : E3 → Bool} (hc : Measurable c) (h : E3) :
    MeasurableSet (diffSet c h) :=
  (measurableSet_eq_fun hc (hc.comp (measurable_add_const h))).compl

/-! ### Step 1 -/

theorem ae_not_mono_of_avoidsAE {c : E3 → Bool} (hc : Measurable c) (hav : AvoidsAE c) :
    ∀ᵐ x ∂(volume : Measure E3), ∀ᵐ p ∂haarFrame, ¬Mono c x p.1 p.2.1 := by
  have h1 : ∀ᵐ x ∂(volume : Measure E3), ∀ᵐ ab ∂(volume : Measure (E3 × E3)),
      ∀ u v : E3, IsGramSchmidt ab.1 ab.2 u v → ¬Mono c x u v := by
    have h := hav
    rw [AvoidsAE, Measure.volume_eq_prod] at h
    exact Measure.ae_ae_of_ae_prod h
  filter_upwards [h1] with x hx
  have hm : MeasurableSet {uv : E3 × E3 | ¬Mono c x uv.1 uv.2} :=
    (measurableSet_mono hc measurable_const measurable_fst measurable_snd).compl
  exact haarFrame_ae_of_gramSchmidt (Q := fun u v => ¬Mono c x u v) hm hx

theorem ae_not_mono_shift {c : E3 → Bool} (hc : Measurable c) {μ : Measure (E3 × E3 × E3)}
    [SFinite μ] (h : ∀ᵐ x ∂(volume : Measure E3), ∀ᵐ p ∂μ, ¬Mono c x p.1 p.2.1)
    {g : E3 × E3 × E3 → E3} (hg : Measurable g) :
    ∀ᵐ x ∂(volume : Measure E3), ∀ᵐ p ∂μ, ¬Mono c (x + g p) p.1 p.2.1 := by
  have m1 : Measurable fun z : E3 × (E3 × E3 × E3) => z.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun z : E3 × (E3 × E3 × E3) => z.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm1 : MeasurableSet {z : E3 × (E3 × E3 × E3) | ¬Mono c z.1 z.2.1 z.2.2.1} :=
    (measurableSet_mono hc measurable_fst m1 m2).compl
  have hm2 : MeasurableSet {z : E3 × (E3 × E3 × E3) | ¬Mono c (z.1 + g z.2) z.2.1 z.2.2.1} :=
    (measurableSet_mono hc (measurable_fst.add (hg.comp measurable_snd)) m1 m2).compl
  rw [Measure.ae_ae_comm hm1] at h
  rw [Measure.ae_ae_comm hm2]
  filter_upwards [h] with p hp
  exact (measurePreserving_add_right volume (g p)).quasiMeasurePreserving.ae hp

/-! ### Step 2 -/

theorem ae_triple (h3 : TwoSphereInequality) {c : E3 → Bool} (hc : Measurable c)
    (hav : AvoidsAE c) :
    ∀ᵐ x ∂(volume : Measure E3), (∀ᵐ p ∂haarFrame, ¬Mono c x p.1 p.2.1) ∧
      ENNReal.ofReal (1 / 5917) ≤ haarFrame
        {p | c (x + p.1) = c (x + p.2.1) ∧ c (x + p.2.1) = c (x + (p.1 + p.2.1))} := by
  have hρ := isHaarFrame_haarFrame
  have := hρ.isProbabilityMeasure
  have base := ae_not_mono_of_avoidsAE hc hav
  have g1 : Measurable fun p : E3 × E3 × E3 =>
      -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (1 / √2 : ℝ) • p.2.2 := by fun_prop
  have g2 : Measurable fun p : E3 × E3 × E3 =>
      -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (√(3 / 2) : ℝ) • p.2.2 := by fun_prop
  have s1 := ae_not_mono_shift hc base g1
  have s2 := ae_not_mono_shift hc base g2
  filter_upwards [base, s1, s2] with x hx h1 h2
  refine ⟨hx, ?_⟩
  refine h3 haarFrame hρ (fun y => c (x + y)) (hc.comp (measurable_const_add x)) ?_ ?_
  · filter_upwards [h1] with p hp using fun hm => hp ((mono_shift_iff c x _ _ _).mp hm)
  · filter_upwards [h2] with p hp using fun hm => hp ((mono_shift_iff c x _ _ _).mp hm)

/-! ### Step 3 -/

/-- **Step 3 of Lemma 4**: the convolution inequality `d_h ≤ 5917 K * d_h`. -/
theorem one_step (h3 : TwoSphereInequality) {c : E3 → Bool} (hc : Measurable c)
    (hav : AvoidsAE c) (h : E3) :
    ∀ᵐ x ∂(volume : Measure E3), x ∈ diffSet c h →
      ENNReal.ofReal (1 / 5917) ≤ cornerMeasure haarFrame ((fun y => x + y) ⁻¹' diffSet c h) := by
  have hG := ae_triple h3 hc hav
  have hGh := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hG
  filter_upwards [hG, hGh] with x hx hxh hxS
  obtain ⟨hx0, hxT⟩ := hx
  have hxh0 := hxh.1
  rw [cornerMeasure_apply _ ((measurable_const_add x) (measurableSet_diffSet hc h))]
  refine hxT.trans ?_
  have hsub : ∀ᵐ p ∂haarFrame,
      p ∈ {p : E3 × E3 × E3 | c (x + p.1) = c (x + p.2.1) ∧
        c (x + p.2.1) = c (x + (p.1 + p.2.1))} →
      p ∈ ({p : E3 × E3 × E3 | p.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} ∪
        {p : E3 × E3 × E3 | p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h}) ∪
        {p : E3 × E3 × E3 | p.1 + p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} := by
    filter_upwards [hx0, hxh0] with p hp0 hph hpT
    have htriple : c (x + p.1) = c (x + p.2.1) ∧ c (x + p.2.1) = c (x + p.1 + p.2.1) := by
      rw [add_assoc]; exact hpT
    rcases translate_corner_changes hxS htriple hp0 hph with h1 | h1 | h1
    · left; left
      show c (x + p.1) ≠ c (x + p.1 + h)
      rwa [add_right_comm x p.1 h]
    · left; right
      show c (x + p.2.1) ≠ c (x + p.2.1 + h)
      rwa [add_right_comm x p.2.1 h]
    · right
      show c (x + (p.1 + p.2.1)) ≠ c (x + (p.1 + p.2.1) + h)
      have e1 : x + (p.1 + p.2.1) = x + p.1 + p.2.1 := (add_assoc _ _ _).symm
      have e2 : x + (p.1 + p.2.1) + h = x + h + p.1 + p.2.1 := by abel
      rwa [e2, e1]
  calc haarFrame {p : E3 × E3 × E3 | c (x + p.1) = c (x + p.2.1) ∧
        c (x + p.2.1) = c (x + (p.1 + p.2.1))}
      ≤ haarFrame (({p : E3 × E3 × E3 | p.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} ∪
        {p : E3 × E3 × E3 | p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h}) ∪
        {p : E3 × E3 × E3 | p.1 + p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h}) :=
        measure_mono_ae hsub
    _ ≤ haarFrame ({p : E3 × E3 × E3 | p.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} ∪
        {p : E3 × E3 × E3 | p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h}) +
        haarFrame {p : E3 × E3 × E3 | p.1 + p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} :=
        measure_union_le _ _
    _ ≤ haarFrame {p : E3 × E3 × E3 | p.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} +
        haarFrame {p : E3 × E3 × E3 | p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} +
        haarFrame {p : E3 × E3 × E3 | p.1 + p.2.1 ∈ (fun y => x + y) ⁻¹' diffSet c h} := by
        gcongr
        exact measure_union_le _ _

/-! ### Step 5: small translations -/

/-- Continuity of translation in `L¹`: for small `h`, the colouring changes under translation
by `h` only on a small part of a given ball. -/
theorem exists_diffSet_small {c : E3 → Bool} (hc : Measurable c) (R : ℝ) {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : E3, ‖h‖ < r → volume (diffSet c h ∩ Metric.ball 0 R) < η := by
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ η := by
    rcases eq_or_ne η ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h, (ENNReal.ofReal_toReal h).le⟩
  have hAm : MeasurableSet (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)) :=
    (hc (measurableSet_singleton true)).inter measurableSet_ball
  have hAf : volume (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hcont : Continuous fun h : E3 =>
      DomAddAct.mk h +ᵥ (indicatorConstLp 1 hAm hAf (1 : ℝ) : Lp ℝ 1 (volume : Measure E3)) :=
    DomAddAct.continuous_mk.vadd continuous_const
  obtain ⟨r, hr, hrf⟩ := (Metric.continuous_iff.mp hcont) 0 ε hε
  refine ⟨min r 1, lt_min hr one_pos, fun h hh => ?_⟩
  have hd := hrf h (by rw [dist_zero_right]; exact lt_of_lt_of_le hh (min_le_left _ _))
  rw [DomAddAct.mk_vadd_indicatorConstLp, DomAddAct.mk_vadd_indicatorConstLp,
    dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top] at hd
  simp only [norm_one, one_mul, ENNReal.toReal_one, div_one, Real.rpow_one] at hd
  have hsub : diffSet c h ∩ Metric.ball 0 R ⊆
      symmDiff ((fun x : E3 => h +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)))
        ((fun x : E3 => (0 : E3) +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1))) := by
    rintro x ⟨hxS, hxR⟩
    have hxR' : ‖x‖ < R := mem_ball_zero_iff.mp hxR
    have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_right _ _)
    have hxS' : c x ≠ c (x + h) := hxS
    rw [Set.mem_symmDiff]
    by_cases hcx : c x = true
    · right
      refine ⟨⟨by simpa using hcx, by simp only [zero_vadd]; rw [mem_ball_zero_iff]; linarith⟩, ?_⟩
      rintro ⟨hc1, -⟩
      have hc1' : c (h + x) = true := hc1
      rw [add_comm] at hc1'
      exact hxS' (hcx.trans hc1'.symm)
    · left
      have hcx' : c x = false := by simpa using hcx
      have hcxh : c (x + h) = true := by
        rcases Bool.eq_false_or_eq_true (c (x + h)) with h1 | h1
        · exact h1
        · exact absurd (hcx'.trans h1.symm) hxS'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show c (h + x) = true
        rw [add_comm]; exact hcxh
      · show h + x ∈ Metric.ball (0 : E3) (R + 1)
        rw [mem_ball_zero_iff]
        calc ‖h + x‖ ≤ ‖h‖ + ‖x‖ := norm_add_le _ _
          _ < R + 1 := by linarith
      · rintro ⟨hc1, -⟩
        have hc1' : c ((0 : E3) + x) = true := hc1
        rw [zero_add] at hc1'
        exact hcx hc1'
  have hfin : volume (symmDiff
      ((fun x : E3 => h +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)))
      ((fun x : E3 => (0 : E3) +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)))) ≠ ∞ := by
    refine ((measure_mono Set.symmDiff_subset_union).trans_lt ?_).ne
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · rw [measure_preimage_vadd]; exact hAf.lt_top
    · rw [measure_preimage_vadd]; exact hAf.lt_top
  calc volume (diffSet c h ∩ Metric.ball 0 R)
      ≤ volume (symmDiff
          ((fun x : E3 => h +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)))
          ((fun x : E3 => (0 : E3) +ᵥ x) ⁻¹' (c ⁻¹' {true} ∩ Metric.ball (0 : E3) (R + 1)))) :=
        measure_mono hsub
    _ < ENNReal.ofReal ε := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hd
    _ ≤ η := hεη

/-! ### Step 6: chaining small translations -/

theorem ae_eq_translate {c : E3 → Bool} {r : ℝ} (hr : 0 < r)
    (hnull : ∀ h : E3, ‖h‖ < r → volume (diffSet c h ∩ Metric.ball 0 3) = 0) (y : E3)
    (hy : ‖y‖ ≤ 2) :
    ∀ᵐ x ∂(volume : Measure E3), x ∈ Metric.ball (0 : E3) 1 → c (x + y) = c x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnr : 2 / (n : ℝ) < r := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hr] at hn
    linarith
  have hh : ‖(n : ℝ)⁻¹ • y‖ < r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le]
    calc (n : ℝ)⁻¹ * ‖y‖ ≤ (n : ℝ)⁻¹ * 2 := by gcongr
      _ = 2 / n := by ring
      _ < r := hnr
  have hk : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure E3),
      x + ((k : ℝ) * (n : ℝ)⁻¹) • y ∉ diffSet c ((n : ℝ)⁻¹ • y) ∩ Metric.ball 0 3 := fun k =>
    (measurePreserving_add_right volume (((k : ℝ) * (n : ℝ)⁻¹) • y)).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp (hnull _ hh))
  filter_upwards [ae_all_iff.mpr hk] with x hx hxb
  have hxb' : ‖x‖ < 1 := mem_ball_zero_iff.mp hxb
  have key : ∀ k : ℕ, k ≤ n → c (x + ((k : ℝ) * (n : ℝ)⁻¹) • y) = c x := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      have hk' : k ≤ n := Nat.le_of_succ_le hkn
      have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
      have hball : x + ((k : ℝ) * (n : ℝ)⁻¹) • y ∈ Metric.ball (0 : E3) 3 := by
        rw [mem_ball_zero_iff]
        have h1 : ‖((k : ℝ) * (n : ℝ)⁻¹) • y‖ ≤ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h2 : (k : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hn0]
            exact hkn'.le
          calc (k : ℝ) * (n : ℝ)⁻¹ * ‖y‖ ≤ 1 * 2 := by gcongr
            _ = 2 := by norm_num
        calc ‖x + ((k : ℝ) * (n : ℝ)⁻¹) • y‖ ≤ ‖x‖ + ‖((k : ℝ) * (n : ℝ)⁻¹) • y‖ :=
              norm_add_le _ _
          _ < 3 := by linarith
      have hnot : x + ((k : ℝ) * (n : ℝ)⁻¹) • y ∉ diffSet c ((n : ℝ)⁻¹ • y) := fun hmem =>
        hx k ⟨hmem, hball⟩
      have heq : c (x + ((k : ℝ) * (n : ℝ)⁻¹) • y) =
          c (x + ((k : ℝ) * (n : ℝ)⁻¹) • y + (n : ℝ)⁻¹ • y) := by
        by_contra hne
        exact hnot hne
      have e : x + (((k + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) • y =
          x + ((k : ℝ) * (n : ℝ)⁻¹) • y + (n : ℝ)⁻¹ • y := by
        push_cast
        module
      rw [e, ← heq]
      exact ih hk'
  have hfin := key n le_rfl
  rwa [mul_inv_cancel₀ hn0.ne', one_smul] at hfin

/-! ### Lemma 4 -/

/-- **Lemma 4**, given Theorem 3: there is no Borel colouring of `ℝ³` for which the
monochromatic unit squares have measure zero in the space of poses. -/
theorem lemma4_of_theorem3 : TwoSphereInequality → NoMeasurableAvoider := by
  rintro h3 ⟨c, hc, hav⟩
  have hρ := isHaarFrame_haarFrame
  have := hρ.isProbabilityMeasure
  -- Steps 3–5: for small `h` the colouring is invariant under translation by `h` on a ball
  have hδ : ENNReal.ofReal (1 / 5917) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    norm_num
  obtain ⟨η, hη, hsmall⟩ := null_of_small (κ := cornerMeasure haarFrame) hδ
    hρ.cornerMeasure_conv_absolutelyContinuous hρ.cornerMeasure_compl_closedBall
  obtain ⟨r, hr, hrs⟩ := exists_diffSet_small hc 7 hη
  have h7 : (3 : ℝ) + 4 = 7 := by norm_num
  have hnull : ∀ h : E3, ‖h‖ < r → volume (diffSet c h ∩ Metric.ball 0 3) = 0 := fun h hh =>
    hsmall (diffSet c h) (measurableSet_diffSet hc h) (one_step h3 hc hav h) 3
      (by rw [h7]; exact hrs h hh)
  -- Step 6: a fixed frame for which almost no square is monochromatic
  have base := ae_not_mono_of_avoidsAE hc hav
  have m1 : Measurable fun z : E3 × (E3 × E3 × E3) => z.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun z : E3 × (E3 × E3 × E3) => z.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm : MeasurableSet {z : E3 × (E3 × E3 × E3) | ¬Mono c z.1 z.2.1 z.2.2.1} :=
    (measurableSet_mono hc measurable_fst m1 m2).compl
  rw [Measure.ae_ae_comm hm] at base
  obtain ⟨p, hp, hpf⟩ := (base.and hρ.isFrame).exists
  have h1 := ae_eq_translate hr hnull p.1 (by rw [hpf.normA]; norm_num)
  have h2 := ae_eq_translate hr hnull p.2.1 (by rw [hpf.normB]; norm_num)
  have h12 := ae_eq_translate hr hnull (p.1 + p.2.1)
    ((norm_add_le _ _).trans (by rw [hpf.normA, hpf.normB]; norm_num))
  have hball : ∀ᵐ x ∂(volume : Measure E3), x ∉ Metric.ball (0 : E3) 1 := by
    filter_upwards [hp, h1, h2, h12] with x hx a1 a2 a12 hxb
    exact hx ⟨a1 hxb, a2 hxb, by rw [add_assoc]; exact a12 hxb⟩
  exact (Metric.measure_ball_pos volume (0 : E3) one_pos).ne'
    (measure_eq_zero_iff_ae_notMem.mpr hball)

end UnitSquare
