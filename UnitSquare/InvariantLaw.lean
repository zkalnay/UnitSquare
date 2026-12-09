module

public import UnitSquare.AlgToReal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# An invariant law of avoiding colourings (Proposition 8, Step 1)

From a colouring `c` avoiding every unit square we construct a law `μ` of random colourings
which avoids every fixed unit square almost surely and is invariant under all translations and
under all rotations about the third coordinate axis (`exists_invariant_avoidLaw`).

In the paper this is the invariant measure on the orbit closure of `c` under the group `G` of
translations and plane rotations, obtained from a Følner sequence.  Here `μ` is the mixture of
the point masses at the colourings `y ↦ c (ρ_θ y + a)` with respect to an iterated invariant
mean over the angle `θ` and the translation `a` (`exists_mixture`, `IsMean.prod`,
`exists_invariant_mean`).  No orbit closure and no weak limit is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### Rotations about the third axis -/

/-- The map `(x₀, x₁, x₂) ↦ (a x₀ - b x₁, b x₀ + a x₁, x₂)`. -/
noncomputable def rotZ (a b : ℝ) (x : E3) : E3 :=
  !₂[a * x 0 - b * x 1, b * x 0 + a * x 1, x 2]

theorem rotZ_apply_zero (a b : ℝ) (x : E3) : rotZ a b x 0 = a * x 0 - b * x 1 := rfl

theorem rotZ_apply_one (a b : ℝ) (x : E3) : rotZ a b x 1 = b * x 0 + a * x 1 := rfl

theorem rotZ_apply_two (a b : ℝ) (x : E3) : rotZ a b x 2 = x 2 := rfl

theorem E3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem rotZ_add (a b : ℝ) (x y : E3) : rotZ a b (x + y) = rotZ a b x + rotZ a b y := by
  refine E3_ext ?_ ?_ ?_
  · simp only [PiLp.add_apply, rotZ_apply_zero]
    ring
  · simp only [PiLp.add_apply, rotZ_apply_one]
    ring
  · simp only [PiLp.add_apply, rotZ_apply_two]

theorem rotZ_smul (a b : ℝ) (r : ℝ) (x : E3) : rotZ a b (r • x) = r • rotZ a b x := by
  refine E3_ext ?_ ?_ ?_
  · simp only [PiLp.smul_apply, rotZ_apply_zero, smul_eq_mul]
    ring
  · simp only [PiLp.smul_apply, rotZ_apply_one, smul_eq_mul]
    ring
  · simp only [PiLp.smul_apply, rotZ_apply_two, smul_eq_mul]

theorem inner_rotZ {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (x y : E3) :
    ⟪rotZ a b x, rotZ a b y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_E3, inner_E3]
  simp only [rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two]
  linear_combination (x 0 * y 0 + x 1 * y 1) * h

/-- The rotation `rotZ a b` as a linear isometry. -/
noncomputable def rotL (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : E3 →ₗᵢ[ℝ] E3 where
  toFun := rotZ a b
  map_add' := rotZ_add a b
  map_smul' := rotZ_smul a b
  norm_map' x := by
    have h1 := inner_rotZ h x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem rotL_apply (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (x : E3) : rotL a b h x = rotZ a b x := rfl

/-- The rotation by the angle `θ` about the third axis. -/
noncomputable def rotA (θ : ℝ) : E3 →ₗᵢ[ℝ] E3 :=
  rotL (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

theorem rotA_add (θ φ : ℝ) (x : E3) : rotA (θ + φ) x = rotA θ (rotA φ x) := by
  refine E3_ext ?_ ?_ ?_
  · simp only [rotA, rotL_apply, rotZ_apply_zero, rotZ_apply_one, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotA, rotL_apply, rotZ_apply_zero, rotZ_apply_one, Real.cos_add, Real.sin_add]
    ring
  · simp only [rotA, rotL_apply, rotZ_apply_two]

theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ θ : ℝ, ∀ x, rotA θ x = rotZ a b x := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    have h1 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1, one_pow])
  have hz : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨a, b⟩, fun x => ?_⟩
  have hc : Real.cos (Complex.arg ⟨a, b⟩) = a := by rw [Complex.cos_arg hz, hn, div_one]
  have hs : Real.sin (Complex.arg ⟨a, b⟩) = b := by rw [Complex.sin_arg, hn, div_one]
  simp only [rotA, rotL_apply, hc, hs]

/-! ### Rigid motions and unit squares -/

theorem mono_comp_affine (c : E3 → Bool) (L : E3 →ₗᵢ[ℝ] E3) (t x u v : E3) :
    Mono (fun y => c (L y + t)) x u v ↔ Mono c (L x + t) (L u) (L v) := by
  have e1 : L (x + u) + t = L x + t + L u := by
    rw [map_add]
    abel
  have e2 : L (x + v) + t = L x + t + L v := by
    rw [map_add]
    abel
  have e3 : L (x + u + v) + t = L x + t + L u + L v := by
    rw [map_add, map_add]
    abel
  show (c (L (x + u) + t) = c (L x + t) ∧ c (L (x + v) + t) = c (L x + t) ∧
    c (L (x + u + v) + t) = c (L x + t)) ↔ _
  rw [e1, e2, e3]
  rfl

theorem not_mono_comp_affine {c : E3 → Bool} (hc : Avoids c) (L : E3 →ₗᵢ[ℝ] E3) (t : E3)
    {x u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ¬Mono (fun y => c (L y + t)) x u v := by
  rw [mono_comp_affine]
  exact hc _ _ _ (by rw [L.norm_map, hu]) (by rw [L.norm_map, hv])
    (by rw [L.inner_map_map, huv])

theorem pullC_preimage_mono (L : E3 →ₗᵢ[ℝ] E3) (x u v : E3) :
    pullC L ⁻¹' {ω : E3 → Bool | Mono ω x u v} = {ω | Mono ω (L x) (L u) (L v)} := by
  ext ω
  have h := mono_comp_affine ω L 0 x u v
  simp only [add_zero] at h
  exact h

theorem dependsOn_pullC_preimage {φ : E3 → E3} {W : Set E3} {A : Set (E3 → Bool)}
    (hA : DependsOn (fun ω => ω ∈ A) W) :
    DependsOn (fun ω => ω ∈ pullC φ ⁻¹' A) (φ '' W) := by
  intro ω ω' h
  exact hA (x := pullC φ ω) (y := pullC φ ω') fun w hw => h (φ w) ⟨w, hw, rfl⟩

/-! ### Laws avoiding every unit square -/

/-- A law of random colourings which avoids every fixed unit square almost surely. -/
structure IsAvoidLaw (P : Measure (E3 → Bool)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  mono_null : ∀ x u v : E3, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → P.real {ω | Mono ω x u v} = 0

/-- The probability that two points receive different colours. -/
noncomputable def dis (P : Measure (E3 → Bool)) (x y : E3) : ℝ := P.real {ω | ω x ≠ ω y}

theorem dis_nonneg (P : Measure (E3 → Bool)) (x y : E3) : 0 ≤ dis P x y := measureReal_nonneg

theorem dis_le_one (P : Measure (E3 → Bool)) [IsProbabilityMeasure P] (x y : E3) :
    dis P x y ≤ 1 := measureReal_le_one

/-- Means of avoiding laws are avoiding laws. -/
theorem exists_avoidLaw_mixture {I : Type*} {Λ : (I → ℝ) → ℝ} (hΛ : IsMean Λ)
    (μ : I → Measure (E3 → Bool)) (hμ : ∀ i, IsAvoidLaw (μ i)) :
    ∃ P : Measure (E3 → Bool), IsAvoidLaw P ∧
      (∀ x y : E3, dis P x y = Λ (fun i => dis (μ i) x y)) ∧
      ∀ (s : Set E3), s.Finite → ∀ A : Set (E3 → Bool), DependsOn (fun ω => ω ∈ A) s →
        P.real A = Λ (fun i => (μ i).real A) := by
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProbabilityMeasure
  obtain ⟨P, hP, hmix⟩ := exists_mixture_finite hΛ μ
  refine ⟨P, ⟨hP, fun x u v hu hv huv => ?_⟩, fun x y => ?_, hmix⟩
  · rw [hmix _ (Set.toFinite _) _ (dependsOn_mono x u v)]
    have e : (fun i => (μ i).real {ω | Mono ω x u v}) = fun _ => 0 := by
      funext i
      exact (hμ i).mono_null x u v hu hv huv
    rw [e, hΛ.zero]
  · exact hmix _ (Set.toFinite _) _ (dependsOn_ne x y)

theorem IsAvoidLaw.dirac {c : E3 → Bool} (hc : Avoids c) (L : E3 →ₗᵢ[ℝ] E3) (t : E3) :
    IsAvoidLaw (Measure.dirac (fun y => c (L y + t))) := by
  refine ⟨inferInstance, fun x u v hu hv huv => ?_⟩
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_mono_event x u v),
    Set.indicator_of_notMem (not_mono_comp_affine hc L t hu hv huv), ENNReal.toReal_zero]

/-- The pullback of an avoiding law under a linear isometry is an avoiding law. -/
theorem IsAvoidLaw.map_pullC {P : Measure (E3 → Bool)} (hP : IsAvoidLaw P) (L : E3 →ₗᵢ[ℝ] E3) :
    IsAvoidLaw (P.map (pullC L)) := by
  have := hP.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_pullC L).aemeasurable).mpr
    inferInstance, fun x u v hu hv huv => ?_⟩
  rw [map_measureReal_apply (measurable_pullC L) (measurableSet_mono_event x u v),
    pullC_preimage_mono]
  exact hP.mono_null _ _ _ (by rw [L.norm_map, hu]) (by rw [L.norm_map, hv])
    (by rw [L.inner_map_map, huv])

theorem dis_map_pullC (P : Measure (E3 → Bool)) (L : E3 → E3) (x y : E3) :
    dis (P.map (pullC L)) x y = dis P (L x) (L y) := by
  rw [dis, map_measureReal_apply (measurable_pullC L) (measurableSet_ne_event x y)]
  rfl

theorem dis_of_shift_invariant {P : Measure (E3 → Bool)} (hinv : ∀ s : E3, P.map (shift s) = P)
    (x y : E3) : dis P x y = dis P 0 (y - x) := by
  have h1 : dis (P.map (shift x)) 0 (y - x) = dis P x y := by
    rw [dis, map_measureReal_apply (measurable_shift x) (measurableSet_ne_event 0 (y - x))]
    show P.real {ω | ω (0 + x) ≠ ω (y - x + x)} = dis P x y
    rw [zero_add, sub_add_cancel]
    rfl
  rw [← h1, hinv x]

/-! ### The invariant law -/

/-- **Proposition 8, Step 1.**  An avoiding colouring yields a law of random colourings which
avoids every fixed unit square almost surely and is invariant under all translations and under
all rotations about the third axis. -/
theorem exists_invariant_avoidLaw {c : E3 → Bool} (hc : Avoids c) :
    ∃ μ : Measure (E3 → Bool), IsAvoidLaw μ ∧ (∀ s : E3, μ.map (shift s) = μ) ∧
      ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → μ.map (pullC (rotZ a b)) = μ := by
  obtain ⟨M₁, hM₁, hinv₁⟩ := exists_invariant_mean E3
  obtain ⟨M₂, hM₂, hinv₂⟩ := exists_invariant_mean ℝ
  have hΛ := hM₁.prod hM₂
  -- the colourings and their point masses
  set col : ℝ × E3 → E3 → Bool := fun i y => c (rotA i.1 y + i.2) with hcol
  have hav : ∀ i : ℝ × E3, IsAvoidLaw (Measure.dirac (col i)) := fun i =>
    IsAvoidLaw.dirac hc (rotA i.1) i.2
  obtain ⟨μ, hμ, -, hmix⟩ := exists_avoidLaw_mixture hΛ (fun i => Measure.dirac (col i)) hav
  have := hμ.isProbabilityMeasure
  have hbd : ∀ A : Set (E3 → Bool), ∀ i : ℝ × E3, |(Measure.dirac (col i)).real A| ≤ 1 :=
    fun A i => by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  -- general principle: invariance under a measurable map which permutes the colourings
  have key : ∀ (T : (E3 → Bool) → (E3 → Bool)), Measurable T →
      (∀ (W : Finset E3) (S : Set (W → Bool)), ∃ s : Set E3, s.Finite ∧
        DependsOn (fun ω => ω ∈ T ⁻¹' (W.restrict ⁻¹' S)) s) →
      (∀ A : Set (E3 → Bool), MeasurableSet A →
        M₂ (fun θ => M₁ (fun a => (Measure.dirac (T (col (θ, a)))).real A)) =
          M₂ (fun θ => M₁ (fun a => (Measure.dirac (col (θ, a))).real A))) →
      μ.map T = μ := by
    intro T hT hdep hperm
    have hpT : IsProbabilityMeasure (μ.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    refine measure_ext_of_finite_dim fun W S => ?_
    have hA := dependsOn_restrict_preimage W S
    have hAm := measurableSet_of_dependsOn hA
    obtain ⟨s, hs, hsdep⟩ := hdep W S
    rw [Measure.map_apply hT hAm]
    have h1 : μ.real (T ⁻¹' (W.restrict ⁻¹' S)) = μ.real (W.restrict ⁻¹' S) := by
      rw [hmix s hs _ hsdep, hmix _ W.finite_toSet _ hA]
      have e : ∀ i : ℝ × E3, (Measure.dirac (col i)).real (T ⁻¹' (W.restrict ⁻¹' S)) =
          (Measure.dirac (T (col i))).real (W.restrict ⁻¹' S) := fun i => by
        rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ (hAm.preimage hT),
          Measure.dirac_apply' _ hAm]
        rfl
      simp only [e]
      exact hperm _ hAm
    rw [measureReal_def, measureReal_def] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  refine ⟨μ, hμ, fun s => ?_, fun a b hab => ?_⟩
  · -- translations
    refine key (shift s) (measurable_shift s) (fun W S => ⟨_, (W.finite_toSet).image _,
      dependsOn_shift_preimage (dependsOn_restrict_preimage W S)⟩) (fun A _ => ?_)
    have e : ∀ θ : ℝ, ∀ a : E3, shift s (col (θ, a)) = col (θ, a + rotA θ s) := fun θ a => by
      funext y
      simp only [shift, hcol, map_add]
      congr 1
      abel
    simp only [e]
    congr 1
    funext θ
    exact hinv₁ (fun a => (Measure.dirac (col (θ, a))).real A) ⟨1, fun a => hbd A (θ, a)⟩ _
  · -- rotations
    obtain ⟨θ₀, hθ₀⟩ := exists_angle hab
    refine key (pullC (rotZ a b)) (measurable_pullC _) (fun W S => ⟨_, (W.finite_toSet).image _,
      dependsOn_pullC_preimage (dependsOn_restrict_preimage W S)⟩) (fun A _ => ?_)
    have e : ∀ θ : ℝ, ∀ t : E3, pullC (rotZ a b) (col (θ, t)) = col (θ + θ₀, t) := fun θ t => by
      funext y
      simp only [pullC, hcol]
      rw [rotA_add, hθ₀]
    simp only [e]
    exact hinv₂ (fun θ => M₁ (fun t => (Measure.dirac (col (θ, t))).real A))
      ⟨1, fun θ => hM₁.abs_le fun t => hbd A (θ, t)⟩ θ₀

end UnitSquare
