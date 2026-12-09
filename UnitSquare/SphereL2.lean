module

public import UnitSquare.FunkHecke
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# `L²` of the sphere and its spherical harmonics

`sphereLaw ρ` is the law of the first vector of a Haar-random frame: the uniform probability
measure on the unit sphere, regarded as a measure on `ℝ³`.

* `polyL2`: polynomials as elements of `L²(sphereLaw ρ)`;
* `IsHaarFrame.denseRange_polyL2`: polynomials are dense (Stone–Weierstrass);
* `harmL2 hρ m`: the closed subspace of spherical harmonics of degree `m`;
* `IsHaarFrame.iSup_harmL2`: the spherical harmonics span a dense subspace (Fischer
  decomposition).
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace Real ENNReal

namespace UnitSquare

variable {ρ : Measure (E3 × E3 × E3)}

/-- The law of the first vector of a Haar-random frame, i.e. the uniform probability measure on
the unit sphere. -/
noncomputable abbrev sphereLaw (ρ : Measure (E3 × E3 × E3)) : Measure E3 := ρ.map Prod.fst

theorem IsHaarFrame.memLp_of_bound (hρ : IsHaarFrame ρ) {f : E3 → ℝ}
    (hf : AEStronglyMeasurable f (sphereLaw ρ)) {C : ℝ} (hC : ∀ x : E3, ‖x‖ = 1 → ‖f x‖ ≤ C) :
    MemLp f 2 (sphereLaw ρ) := by
  have := hρ.isProbabilityMeasure
  exact MemLp.of_bound hf C (by filter_upwards [hρ.ae_norm_fst] with x hx using hC x hx)

theorem IsHaarFrame.memLp_pfun (hρ : IsHaarFrame ρ) (Q : Poly) :
    MemLp (pfun Q) 2 (sphereLaw ρ) := by
  obtain ⟨C, hC⟩ := exists_bound_pfun Q
  exact hρ.memLp_of_bound (continuous_pfun Q).aestronglyMeasurable hC

/-- A polynomial as an element of `L²` of the sphere. -/
noncomputable def polyL2 (hρ : IsHaarFrame ρ) : Poly →ₗ[ℝ] Lp ℝ 2 (sphereLaw ρ) where
  toFun Q := (hρ.memLp_pfun Q).toLp (pfun Q)
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall fun x => by simp)
  map_smul' c Q := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall fun x => by simp)

theorem polyL2_apply (hρ : IsHaarFrame ρ) (Q : Poly) :
    polyL2 hρ Q = (hρ.memLp_pfun Q).toLp (pfun Q) := rfl

/-- The inner product of two `L²` classes of real functions. -/
theorem inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-! ### Spherical harmonics -/

/-- Homogeneous harmonic polynomials of degree `m`. -/
noncomputable def harmPoly (m : ℕ) : Submodule ℝ Poly :=
  homogeneousSubmodule (Fin 3) ℝ m ⊓ LinearMap.ker lap

theorem mem_harmPoly {m : ℕ} {Q : Poly} : Q ∈ harmPoly m ↔ Q.IsHomogeneous m ∧ lap Q = 0 := by
  rw [harmPoly, Submodule.mem_inf, mem_homogeneousSubmodule, LinearMap.mem_ker]

/-- Spherical harmonics of degree `m`: the closure in `L²` of the homogeneous harmonic
polynomials of degree `m`.  (The closure changes nothing, the space being finite dimensional,
but this way completeness is free.) -/
noncomputable def harmL2 (hρ : IsHaarFrame ρ) (m : ℕ) : Submodule ℝ (Lp ℝ 2 (sphereLaw ρ)) :=
  ((harmPoly m).map (polyL2 hρ)).topologicalClosure

theorem polyL2_mem_harmL2 (hρ : IsHaarFrame ρ) {m : ℕ} {Q : Poly} (hQ : Q ∈ harmPoly m) :
    polyL2 hρ Q ∈ harmL2 hρ m :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hQ)

/-- On the unit sphere, `r² = 1`. -/
theorem polyL2_rsq_pow_mul (hρ : IsHaarFrame ρ) (k : ℕ) (Y : Poly) :
    polyL2 hρ (rsq ^ k * Y) = polyL2 hρ Y := by
  rw [polyL2_apply, polyL2_apply, MemLp.toLp_eq_toLp_iff]
  filter_upwards [hρ.ae_norm_fst] with x hx
  rw [pfun_mul, pfun_pow, pfun_rsq, hx]
  simp

theorem polyL2_mem_iSup (hρ : IsHaarFrame ρ) (P : Poly) :
    polyL2 hρ P ∈ ⨆ m, (harmPoly m).map (polyL2 hρ) := by
  have h : Submodule.span ℝ harmSet ≤ (⨆ m, (harmPoly m).map (polyL2 hρ)).comap (polyL2 hρ) := by
    refine Submodule.span_le.mpr ?_
    rintro F ⟨k, j, Y, hY, hL, rfl⟩
    show polyL2 hρ (rsq ^ k * Y) ∈ ⨆ m, (harmPoly m).map (polyL2 hρ)
    rw [polyL2_rsq_pow_mul]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem (mem_harmPoly.mpr ⟨hY, hL⟩))
  exact h (mem_span_harmSet P)

/-! ### Density of polynomials -/

/-- The coordinate functions, as continuous maps. -/
noncomputable def coordC (i : Fin 3) : C(E3, ℝ) := ⟨fun x => x i, continuous_coord i⟩

theorem aeval_coordC_apply (P : Poly) (x : E3) : (aeval coordC P) x = pfun P x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pfun]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp, pfun, coordC]

/-- Stone–Weierstrass on the unit sphere: continuous functions are uniform limits of
polynomials. -/
theorem exists_poly_near (f : C(E3, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Poly, ∀ x : E3, ‖x‖ = 1 → ‖pfun P x - f x‖ < ε := by
  have hsep : (aeval coordC : Poly →ₐ[ℝ] C(E3, ℝ)).range.SeparatesPoints := by
    intro x y hxy
    have hi : ∃ i, x i ≠ y i := by
      by_contra h
      apply hxy
      ext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hi
    exact ⟨fun x => x i, ⟨coordC i, (AlgHom.mem_range _).mpr ⟨X i, aeval_X _ _⟩, rfl⟩, hi⟩
  obtain ⟨g, hgA, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hsep f
      (isCompact_sphere (0 : E3) 1) hε
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).mp hgA
  refine ⟨P, fun x hx => ?_⟩
  have h := hg x (mem_sphere_zero_iff_norm.mpr hx)
  rwa [aeval_coordC_apply] at h

/-- Polynomials are dense in `L²` of the sphere. -/
theorem IsHaarFrame.denseRange_polyL2 (hρ : IsHaarFrame ρ) : DenseRange (polyL2 hρ) := by
  have := hρ.isProbabilityMeasure
  have hd := Lp.boundedContinuousFunction_dense ℝ (sphereLaw ρ) (p := 2) (by norm_num)
  refine dense_closure.mp (hd.mono ?_)
  intro f hf
  obtain ⟨f₀, hf₀⟩ := Lp.mem_boundedContinuousFunction_iff.mp hf
  have hae : (f : E3 → ℝ) =ᵐ[sphereLaw ρ] f₀ := by
    have h := f₀.toContinuousMap.coeFn_toAEEqFun (sphereLaw ρ)
    rw [hf₀] at h
    exact h
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_poly_near f₀.toContinuousMap (half_pos hε)
  refine ⟨polyL2 hρ P, Set.mem_range_self P, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have hb : ∀ᵐ x ∂(sphereLaw ρ), ‖(f - polyL2 hρ P) x‖ ≤ ε / 2 := by
    filter_upwards [hae, Lp.coeFn_sub f (polyL2 hρ P), (hρ.memLp_pfun P).coeFn_toLp,
      hρ.ae_norm_fst] with x h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h1, polyL2_apply, h3, norm_sub_rev]
    exact (hP x h4).le
  have h := Lp.norm_le_of_ae_bound (half_pos hε).le hb
  have h1 : measureUnivNNReal (sphereLaw ρ) = 1 := by simp [measureUnivNNReal]
  rw [h1] at h
  simpa using h

/-- The spherical harmonics span a dense subspace of `L²` of the sphere. -/
theorem IsHaarFrame.iSup_harmL2 (hρ : IsHaarFrame ρ) :
    (⨆ m, harmL2 hρ m).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hd : f ∈ closure (Set.range (polyL2 hρ)) := hρ.denseRange_polyL2 f
  show f ∈ closure ((⨆ m, harmL2 hρ m : Submodule ℝ (Lp ℝ 2 (sphereLaw ρ))) : Set _)
  refine closure_mono ?_ hd
  rintro _ ⟨P, rfl⟩
  have h2 : (⨆ m, (harmPoly m).map (polyL2 hρ)) ≤ ⨆ m, harmL2 hρ m :=
    iSup_mono fun m => Submodule.le_topologicalClosure _
  exact h2 (polyL2_mem_iSup hρ P)

end UnitSquare
