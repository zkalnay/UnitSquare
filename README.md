# Monochromatic unit squares in ℝ³ — Lean 4 formalization

Note: "I" means Claude

A Lean 4 / Mathlib formalization of the manuscript
*"Every two-colouring of Euclidean three-space contains a monochromatic unit square"*
(8 December 2026).

**Status in one line:** Lean checks the whole argument, including the theorem that the paper
cites from the literature (Lemma 7, the rotation-averaging theorem of Hoff, Hu and Liu). There
is no `sorry`, and Theorem 1 depends only on Lean's three standard axioms.

Two things to know before relying on it:

* **Part of the proof of Lemma 7 is not written here.** Lemma 7 needs a uniqueness theorem for
  rotation-invariant measures on the dual of the algebraic plane. Its Lean proof (30 files,
  about 16,000 lines) is taken from the public `openai/math` repository (Apache-2.0) and
  adapted to this Lean version. See "How Lemma 7 is proved" and "Sources and licence".
* **What Lean certifies is the statement `monochromatic_unit_square` below.** It uses only
  Mathlib's definitions (Euclidean space, norm, inner product). Lean does not certify that the
  intermediate Lean statements say the same as the numbered statements of the paper. That
  comparison is mine; "Formalization choices to review" lists where it involves a judgment.

## The main statement

```lean
theorem monochromatic_unit_square (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x
```

`E3` is `EuclideanSpace ℝ (Fin 3)`. `monochromatic_unit_square'` is the same for maps into any
two-element type.

These versions are provided:

| Theorem | File | Depends on |
|---|---|---|
| `monochromatic_unit_square`, `monochromatic_unit_square'` | `Blueprint.lean` | **nothing**: Theorem 1; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only |
| `monochromatic_unit_square_of_measurable` | `Reduction.lean` | nothing: Theorem 1 for measurable `c` (part (i) of the paper). Its proof uses neither Lemma 7 nor the files under `OAI/` |
| `monochromatic_unit_square_of_lemma7` | `Reduction.lean` | Theorem 1 with `Lemma7` (Lemma 7 of the paper) as an explicit hypothesis. Its proof does not use the files under `OAI/` |
| `monochromatic_unit_square_of_rotationAveraging`, `monochromatic_unit_square_of_algLaws`, `monochromatic_unit_square_of_stationaryLaw` | `Reduction.lean` | intermediate forms: from Lemma 7 for colourings of `ℝ³`; from Proposition 8; from Proposition 10 |
| `monochromatic_unit_square_of_two`, `monochromatic_unit_square_of_three`, `monochromatic_unit_square_of` | `Reduction.lean`, `Conditional.lean` | older forms with the rounding step, Lemma 4 and the harmonic expansion as further hypotheses, all of them now theorems |

## Part (i) is complete

```lean
theorem theorem3 {ρ : Measure (E3 × E3 × E3)} (hρ : IsHaarFrame ρ) {c : E3 → Bool}
    (hc : Measurable c)
    (h₁ : ∀ᵐ p ∂ρ, ¬Mono c (-(1/2 : ℝ) • p.1 - (1/2 : ℝ) • p.2.1 + (1/√2 : ℝ) • p.2.2) p.1 p.2.1)
    (h₂ : ∀ᵐ p ∂ρ, ¬Mono c (-(1/2 : ℝ) • p.1 - (1/2 : ℝ) • p.2.1 + (√(3/2) : ℝ) • p.2.2) p.1 p.2.1) :
    ENNReal.ofReal (1 / 5917) ≤ ρ {p | c p.1 = c p.2.1 ∧ c p.2.1 = c (p.1 + p.2.1)}

theorem isHaarFrame_haarFrame : IsHaarFrame haarFrame

theorem lemma4 : ¬∃ c : E3 → Bool, Measurable c ∧ AvoidsAE c

theorem monochromatic_unit_square_of_measurable {c : E3 → Bool} (hc : Measurable c) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x
```

All four use only the axioms `propext`, `Classical.choice`, `Quot.sound`. In `theorem3`, `ρ` is
the law of the frame `(R e₁, R e₂, R e₃)` of a Haar-random orthogonal map (choice 4 below);
`haarFrame` is a concrete such law, so the theorem is not vacuous.

## The rounding step of Theorem 12 is complete

```lean
structure IsRadialLaw (P : Measure (E3 → Bool)) (ν : Measure ℝ) : Prop
  -- P is a probability measure on colourings; every fixed unit square is a.s. not
  -- monochromatic; P is invariant under translations and under exchanging the colours;
  -- E[s_x s_y] = ∫ sinc(t |x - y|) dν(t) for x ≠ y, with ν(ℝ) ≤ 1 carried by [0, ∞)

theorem rounding : (∃ P ν, IsRadialLaw P ν) → ∃ c : E3 → Bool, Measurable c ∧ AvoidsAE c

theorem not_exists_isRadialLaw : ¬∃ P ν, IsRadialLaw P ν

theorem monochromatic_unit_square_of_stationaryLaw
    (h10 : (∃ c : E3 → Bool, Avoids c) → ∃ P ν, IsRadialLaw P ν) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x
```

`rounding` is Steps 1–7 of Theorem 12. With Lemma 4 it shows that no law as in the conclusion
of Proposition 10 exists (`not_exists_isRadialLaw`). All three use only the standard axioms.

## Propositions 8 and 10 are proved from Lemma 7

```lean
theorem algLaws_of_lemma7 : Lemma7 → AlgLaws                           -- Proposition 8
theorem algebraicRealization : AlgebraicRealization                    -- the transfer step
theorem stationaryLaw_of_prop8 : AlgLaws → StationaryLaw               -- Proposition 10

theorem monochromatic_unit_square_of_lemma7 (h7 : Lemma7) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x
```

All four use only the standard axioms.

The paper uses the transfer principle for real closed fields in Lemma 6 and in Step 1 of
Proposition 10. Mathlib has no such theorem. What the proof needs is proved here directly:

```lean
theorem exists_algebraic_approx : ∀ (n : ℕ) (x : Fin n → ℝ) (ε : ℝ), 0 < ε →
    ∃ x' : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (x' i)) ∧ (∀ i, |x' i - x i| < ε) ∧
      ∀ P : MvPolynomial (Fin n) ℚ, evq x P = 0 → evq x' P = 0

def AlgebraicRealization : Prop :=
  ∀ (J : Finset E3) (ε : ℝ), 0 < ε → ∃ φ : E3 → E3,
    (∀ x ∈ J, IsAlgPt (φ x)) ∧ (∀ x ∈ J, ‖φ x - x‖ < ε) ∧
    ∀ x u v : E3, x ∈ J → x + u ∈ J → x + v ∈ J → x + u + v ∈ J →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      ‖φ (x + u) - φ x‖ = 1 ∧ ‖φ (x + v) - φ x‖ = 1 ∧
        ⟪φ (x + u) - φ x, φ (x + v) - φ x⟫_ℝ = 0 ∧
        φ (x + u + v) = φ x + (φ (x + u) - φ x) + (φ (x + v) - φ x)
```

`evq x P` is the value at `x` of a polynomial `P` with rational coefficients, and `IsAlgPt x`
means that the three coordinates of `x` are algebraic over `ℚ`. So every real point can be
moved slightly to a point with algebraic coordinates satisfying the same rational polynomial
equations, and a finite configuration in `ℝ³` can be moved slightly to algebraic points so
that its unit squares stay unit squares.

## Lemma 7 is proved

Lemma 7 is the theorem that the paper takes from the literature: Hoff, Hu and Liu,
arXiv:2611.14131, Theorem 19 (a November 2026 preprint). Here it is the theorem
`lemma7_proof : Lemma7` in `Lemma7Proof.lean`, which uses only the standard axioms.

```lean
def algPts : AddSubgroup E3                      -- K³: the points with algebraic coordinates
def shiftK (a : algPts) (ω : algPts → Bool) : algPts → Bool := fun z => ω (z + a)
def rotK (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (ω : algPts → Bool) :
    algPts → Bool := fun z => ω ⟨rotZ a b z, _⟩   -- rotZ a b (x₀,x₁,x₂) = (a x₀ - b x₁, b x₀ + a x₁, x₂)

def Lemma7 : Prop :=
  ∀ μ : Measure (algPts → Bool), IsProbabilityMeasure μ →
    (∀ a : algPts, μ.map (shiftK a) = μ) →
    (∀ (a b : ℝ) (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b), a ^ 2 + b ^ 2 = 1 →
      μ.map (rotK a b ha hb) = μ) →
    ∀ (N : ℕ) (z : Fin N → algPts) (β : Fin N → ℝ) (M : ℝ), (∀ l, z l ≠ 0) →
      (∀ (R : E3 →ₗᵢ[ℝ] E3) (hR : ∀ x, IsAlgPt x → IsAlgPt (R x)),
        LinearMap.det R.toLinearMap = 1 →
        ∑ l, β l * ∫ ω, spin (ω 0) * spin (ω ⟨R (z l), hR _ (z l).2⟩) ∂μ ≤ M) →
      ∃ ν : Measure ℝ≥0∞, IsProbabilityMeasure ν ∧
        ∑ l, β l * ∫ t, sincTop ‖(z l : E3)‖ t ∂ν ≤ M
```

`Lemma7` is Lemma 7 of the paper for the alphabet `{false, true}` and the spin as the only
observable. This is how each clause renders the paper's statement:

* A colouring of `K³` is a function `algPts → Bool`. `μ` is a measure on the product
  σ-algebra, which is the Borel σ-algebra of the configuration space because `K³` is
  countable.
* `G`-invariance is stated for the generators of `G`: translations by points of `K³`, and
  rotations of the first two coordinates by `(a, b)` with `a, b ∈ K` and `a² + b² = 1`.
* `SO(3, K)` is the set of linear isometries `R` of `ℝ³` with determinant 1 and
  `R(K³) ⊆ K³`. (The entries of the matrix of `R` are the coordinates of the `R eⱼ`.)
* The spin takes the values ±1, so the sum of the second moments is 1.
* The constant `b₀` of the paper is 0. The general case follows by replacing `M` with
  `M - b₀`.
* `sincTop h t` is `sinc(t h)` for `t < ∞` and 0 for `t = ∞`; `ν` is a probability measure
  on `[0, ∞]`. The integral of the finite sum is written as the sum of the integrals.

The proof of Proposition 8 uses a form for laws of colourings of all of `ℝ³`
(`RotationAveraging`). It is derived from `Lemma7` by restricting colourings to `K³`
(`rotationAveraging_of_lemma7`).

* **What I compared.** I checked `Lemma7` against Lemma 7 as stated in the manuscript. The
  manuscript derives its Lemma 7 from Theorem 19 of the preprint; that derivation is no longer
  something to trust, because `Lemma7` itself is proved here.
* **How it is proved** is described under "How Lemma 7 is proved" below. In short: Bochner's
  theorem for the countable group `K³`, a uniqueness theorem for rotation-invariant measures
  on a dual group (taken from `openai/math`), an averaging step, and the Haar average of a
  plane wave.

## What is proved

| Paper | Lean | File |
|---|---|---|
| Theorem 3, Step 2 (sign patterns of Figure 4) | `side_sum_nonpos`, `six_sum_nonpos`, `triple_sum_eq` | `Signs.lean` |
| Theorem 3, Step 4 (linear-programming bound) | `trace_mul_nonneg`, `lp_bound`, `GramData.triple_bound` | `Certificate.lean`, `TwoSphere.lean` |
| Theorem 3, Step 5 (H_l positive definite, l ≤ 15) | `cert_0 … cert_15`, exact determinants `det_0 … det_15` | `CertificateCases.lean` |
| Theorem 3, Step 6 (l ≥ 16) | `energy_antitone`, `abs_legendre_lt_quarter`, `det_tail` | `Legendre.lean`, `Certificate.lean` |
| Equation (3) for every l | `certificate` | `Certificate.lean` |
| Lemma 2 and Theorem 3, Step 3 (harmonic expansion, Funk–Hecke) | `harmonicExpansion`, `inner_pull_harm` | `Expansion.lean` |
| **Theorem 3** | `theorem3`, `twoSphereInequality` | `Reduction.lean` (from `theorem3_of_expansion` in `Theorem3.lean`) |
| Existence of the Haar frame law (Gram–Schmidt of three uniform points of the ball) | `isHaarFrame_haarFrame`, `haarFrame_ae_of_gramSchmidt` | `HaarFrameLaw.lean` |
| Lemma 4, Steps 1–2 (good centres, monochromatic triples) | `ae_not_mono_of_avoidsAE`, `ae_not_mono_shift`, `ae_triple` | `Lemma4.lean` |
| Lemma 4, Step 3 (Figure 6, convolution inequality) | `translate_corner_changes`, `one_step` | `Steps.lean`, `Lemma4.lean` |
| Lemma 4, Step 4 (`K * K` is absolutely continuous) | `IsHaarFrame.map_coord` (Archimedes), `IsHaarFrame.radMass_ae_zero`, `IsHaarFrame.sum_absolutelyContinuous` | `Archimedes.lean`, `SphereConv.lean` |
| Lemma 4, Step 5 (small translations) | `null_of_small`, `exists_diffSet_small` | `SphereConv.lean`, `Lemma4.lean` |
| Lemma 4, Step 6 | `ae_eq_translate` | `Lemma4.lean` |
| **Lemma 4** | `lemma4_of_theorem3`, `lemma4` | `Lemma4.lean`, `Reduction.lean` |
| **Theorem 1 for Borel colourings** | `monochromatic_unit_square_of_measurable` | `Reduction.lean` |
| Lemma 11, Step 1 (Figure 8) | `par_split`, `par_four`, `Rect.Small.unit`, `Rect.par_eq` | `Parity.lean`, `GadgetCoord.lean`, `Gadget.lean` |
| Lemma 11, Step 2 (Figure 9) | `par_three`, `gad_parity` | `Parity.lean`, `GadgetRect.lean`, `Gadget.lean` |
| Lemma 11, Step 3 (generic rotation) | `countable_bad`, `coord_gadget` | `Gadget.lean` |
| **Lemma 11** | `lemma11` (in ℝ³), `exists_gadget` (any inner product space) | `GadgetSpace.lean` |
| Theorem 12, Step 1 (the continuous part `F` and the residuals) | `FH`, `inner_FH_FH`, `inner_FH_rH`, `inner_rH_rH`, `ae_abs_FH_le`, `shiftH_FH`, `continuous_FH` | `SpinLaw.lean` |
| Theorem 12, Steps 2–3 (separability, exceptional displacements, conditional pair products) | `isSeparable_monoSet`, `countable_inner_rH`, `integral_mono_rb`, `exists_exceptional`, `exists_pair_identity` | `SpinPoly.lean` |
| Theorem 12, Step 4 (even splits) | `even_split_indicator`, `neg_half_six_spin` | `Signs.lean`, `ParityTest.lean` |
| Theorem 12, Step 5 (parity inequality) | `exists_par_eq_zero`, `exists_balanced_square`, `gadget_pointwise`, `gadget_test`, `ae_parity_base` | `Parity.lean`, `Steps.lean`, `ParityTest.lean`, `ParityLimit.lean` |
| Theorem 12, Step 6 (both signs) | `both_signs`, `sign_colouring_not_mono`, `ae_not_mono_sign` | `Rounding.lean`, `ParityLimit.lean` |
| Theorem 12, Step 7 (jointly measurable version, Tonelli) | `measurable_version`, `ae_version_eq`, `ae_not_mono_signCol` | `MeasurableVersion.lean` |
| **Theorem 12, Steps 1–7** | `rounding_proof`, `rounding`, `not_exists_isRadialLaw` | `MeasurableVersion.lean`, `Reduction.lean` |
| The invariant measure used with Lemma 7 (the paper cites Hoff–Hu–Liu, Lemma 10) and Proposition 8, Step 1 | `exists_invariant_mean`, `exists_invariant_avoidLaw` | `Means.lean`, `InvariantLaw.lean` |
| Proposition 8, Step 2 (separation, given Lemma 7) | `exists_mem_corrSet_closure_radSet` | `PairCorrelations.lean` |
| Proposition 8, Step 3 (weak compactness of spectral measures) | `exists_weak_limit` | `WeakLimit.lean` |
| Lemma 7 for laws of colourings of `ℝ³`, from Lemma 7 as stated (restriction to `K³`) | `rotationAveraging_of_lemma7` | `Lemma7.lean` |
| **Proposition 8, given Lemma 7** | `algLaws_of_rotationAveraging`, `algLaws_of_lemma7` | `PairCorrelations.lean`, `Reduction.lean` |
| The transfer step of Lemma 6 and Proposition 10, Step 1 (algebraic points with the same rational relations; algebraic realizations) | `exists_algebraic_approx`, `algebraicRealization_proof` | `Specialize.lean`, `Realization.lean` |
| Proposition 10, Step 1 (from algebraic to real points) | `finiteLaws_of_algLaws` | `AlgToReal.lean` |
| Proposition 10, Steps 2–5 (consistent family, symmetrization, extension to a measure) | `exists_mixture`, `exists_preLaw`, `exists_invariant_preLaw`, `isRadialLaw_of_preLaw`, `stationaryLaw_of_finiteLaws` | `Mixture.lean`, `FiniteLaws.lean` |
| **Proposition 10, given Proposition 8** | `stationaryLaw_of_algLaws`, `stationaryLaw_of_prop8` | `AlgToReal.lean`, `Reduction.lean` |
| Theorem 1 from Lemma 4 and Theorem 12 | `exists_mono_unit_square_of` | `Main.lean` |
| **Theorem 1 from Lemma 7** | `monochromatic_unit_square_of_lemma7` | `Reduction.lean` |
| Lemma 7: the uniqueness theorem for rotation-invariant measures on the dual of the algebraic plane (from `openai/math`) | `OAI.PlaneFiveColor.Spectral.finite_wild_fourier` | `OAI/PlaneSpectrum/Ergodicity.lean` |
| Lemma 7: the dual of `K³`, Bochner's theorem for the pair correlation | `mem_range_j3`, `integral_ev3_spinMeasure`, `spinMeasure_map_act12` | `DualK3.lean`, `SpinSpectrum.lean` |
| Lemma 7: Lemmas 16–18 of Hoff, Hu and Liu | `integral_compl_eval_eq_zero`, `integral_A12_ev3`, `mean_corrK_eq` | `Wild.lean`, `Lemma7Proof.lean` |
| Lemma 7: from rotations with algebraic entries to the Haar average | `exists_spectral_of_algFrames` | `RotationAverage.lean` |
| **Lemma 7** | `lemma7_proof`, `lemma7` | `Lemma7Proof.lean`, `Blueprint.lean` |
| **Theorem 1** | `monochromatic_unit_square` | `Blueprint.lean` |

### How the proved pieces are connected

* The certificate, the linear-programming bound and the sign identities prove
  `HarmonicExpansion → TwoSphereInequality`; with `harmonicExpansion` this gives Theorem 3.
* Theorem 3, applied to the concrete law `haarFrame`, gives Lemma 4, hence Theorem 1 for
  Borel colourings.
* `lemma11`, `exists_balanced_square` and `both_signs` feed the rounding step `rounding`
  (Theorem 12, Steps 1–7), which turns a stationary law into a Borel colouring avoiding almost
  every unit square. Lemma 4 excludes such a colouring, so no stationary law exists.
* Proposition 10 (`StationaryLaw`) supplies a stationary law from an avoiding colouring. It is
  proved from Proposition 8, and Proposition 8 from the rotation-averaging theorem (Lemma 7),
  which is proved as described next. This closes the argument.

### How Lemma 7 is proved

About 1,850 lines of this project (`DualK3.lean`, `SpinSpectrum.lean`, `Wild.lean`,
`MeanMeasure.lean`, `RotationAverage.lean`, `Lemma7Proof.lean`), on top of the files under
`UnitSquare/OAI/`. The proof follows Section 2 of Hoff, Hu and Liu (their Lemmas 16–18 and
Theorem 19) in dimension three and for one observable. Write `K` for the field of real
algebraic numbers and `C(p) = E[s₀ s_p]` for `p ∈ K³`.

| Step | Lean | File |
|---|---|---|
| **The uniqueness theorem** (Theorem 12 of Hoff, Hu and Liu, who cite it from an earlier paper): a finite measure on the dual of the discrete group `K(i)`, invariant under the rotations with algebraic entries and with no mass on the continuous characters, has zero Fourier coefficients at every nonzero point | `OAI.PlaneFiveColor.Spectral.finite_wild_fourier` | `OAI/PlaneSpectrum/Ergodicity.lean` and its 29 dependencies |
| The dual group `D3` of the discrete group `K³`: restrictions to coordinate planes and axes, dual actions of the rotations, the continuous characters `j3 ξ` (`ξ ∈ ℝ³`); a character continuous on the plane (1,3) and on the second axis is one of them | `res12`, `res13`, `res2`, `act12`, `act13`, `j3`, `mem_range_j3` | `DualK3.lean` |
| Bochner's theorem for the pair correlation: `C(p) = ∫ χ(p) dλ(χ)` for a measure `λ` on `D3`, invariant under the rotations of the plane (1,2). The measure is the spectral measure of the spin at the origin for the unitary representation of `K³` by translations on `L²(μ)` | `spinRep`, `spinMeasure`, `integral_ev3_spinMeasure`, `spinMeasure_map_act12` | `SpinSpectrum.lean` |
| Lemma 16: for an invariant finite measure, the part off the continuous characters has zero Fourier coefficients at nonzero points, even against a bounded invariant factor | `integral_compl_eval_eq_zero` | `Wild.lean` |
| Lemma 17: `C(p) = ∫_{A12} χ(p) dλ` when `(p₁, p₂) ≠ 0`, where `A12` is the set of characters continuous on the plane (1,2) | `integral_A12_ev3` | `Lemma7Proof.lean` |
| Averaging the push-forwards of a measure on a compact space with a mean (Riesz–Markov) | `meanMeasure`, `meanMeasure_map_eq`, `meanMeasure_map_of_invariant` | `MeanMeasure.lean` |
| Lemma 18: let `τ` be the average, over the rotations `U` of the plane (1,3), of the rotated copies of `λ` restricted to `A12`. It is invariant under these rotations and carried by the characters continuous on the second axis. If `p₂ ≠ 0` and `(p₁, p₃) ≠ 0`, the average of `C(Up)` is `∫ cos⟨ξ, p⟩ dΛ(ξ)` for a measure `Λ` on `ℝ³` of mass at most 1 | `tauK`, `tauK_map_act13`, `tauK_A2_compl`, `mean_corrK_eq` | `Lemma7Proof.lean` |
| Theorem 19, last step: the resulting inequality for rotations with algebraic entries extends to all rotations by density and continuity, and is then integrated over the Haar measure, where the average of `cos⟨ξ, Rz⟩` is `sinc(\|ξ\| \|z\|)` | `mem_closure_algFrames`, `integral_cos_inner_frameVec`, `exists_spectral_of_algFrames` | `RotationAverage.lean` |
| **Lemma 7** | `lemma7_proof` | `Lemma7Proof.lean` |

* **An invariant mean instead of a Følner sequence and Prokhorov's theorem.** The preprint
  averages over a Følner sequence and takes a weak limit. Here the average is taken with an
  invariant mean on the abelian group of rotations of the plane (1,3)
  (`exists_invariant_mean`, already used for Proposition 8), and the limit measure comes from
  the Riesz–Markov theorem.
* **Density of algebraic rotations** is `exists_algebraic_approx` again: an orthonormal frame
  can be moved slightly to one with algebraic coordinates, because orthonormality is a system
  of rational polynomial equations.
* **Determinant.** `Lemma7` assumes the inequality for rotations of determinant 1. The
  algebraic frames produced by the density argument may have determinant −1; then `−R` is
  used, with `C(−p) = C(p)`.
* **What comes from `openai/math`.** The 30 files under `UnitSquare/OAI/` are the import
  closure of the file containing `finite_wild_fourier`. They were written for Lean 4.34.
  Making them compile with Lean 4.36 and Mathlib v4.36.0 took changes to 27 lines in 12 files,
  listed in the header of each file. Four of these touch statements of auxiliary lemmas: two
  were rewritten in the current Mathlib form (`EventuallyConst` of a set became
  `EventuallyEmptyOrUniv`), and two got an implicit argument written out. The statements that
  this project uses directly are unchanged. Besides `finite_wild_fourier`, this project uses
  their spectral calculus for commuting unitary operators (`CommutingSpectral.calculus`,
  `VectorMeasure.measure` and the lemmas about them).
* **What I did not check.** I read the statements that are used here. I did not review the
  16,000 lines of proofs taken from `openai/math`; Lean checks them.

### How Propositions 8 and 10 are proved

About 2,400 lines (`Means.lean`, `Mixture.lean`, `FiniteLaws.lean`, `AlgToReal.lean`,
`InvariantLaw.lean`, `WeakLimit.lean`, `PairCorrelations.lean`, `Lemma7.lean`,
`Specialize.lean`, `Realization.lean`). The compactness arguments of the paper are replaced by *means*: positive
normalized linear functionals on bounded functions.

| Step | Lean | File |
|---|---|---|
| Limits along an ultrafilter are means; every commutative group has an invariant mean (iterated Cesàro averages, then an ultrafilter limit) | `isMean_umean`, `abs_avgL_shift_sub_le`, `exists_invariant_mean` | `Means.lean` |
| A mean of laws of random colourings is a law: `P(A) = Λ(i ↦ μ_i(A))` for events depending on finitely many points (Kolmogorov extension) | `exists_mixture`, `measure_ext_of_finite_dim` | `Mixture.lean` |
| Prop. 8, Step 1: the mixture of the point masses at `y ↦ c(ρ_θ y + a)` over an invariant mean in `(θ, a)` is an invariant law of avoiding colourings | `exists_invariant_avoidLaw` | `InvariantLaw.lean` |
| Lemma 7 applies to laws on colourings of `ℝ³`: restrict to `K³`; keep the part of `ν` on `[0, ∞)` | `rotationAveraging_of_lemma7`, `integral_finPart` | `Lemma7.lean` |
| Prop. 8, Step 2: the compact convex set of pair-correlation vectors of avoiding laws meets the closure of the radial vectors (Hahn–Banach separation, Lemma 7) | `isCompact_corrSet`, `convex_radSet`, `exists_mem_corrSet_closure_radSet` | `PairCorrelations.lean` |
| Prop. 8, Step 3: weak compactness of probability measures on `[0, ∞]`; one spectral measure for all finite sets | `continuous_sincTop`, `exists_weak_limit`, `algLaws_of_rotationAveraging` | `WeakLimit.lean`, `PairCorrelations.lean` |
| The transfer step: pseudo-division, sign change at a simple root, induction on the number of coordinates | `exists_pseudo_div`, `exists_sign_change`, `exists_algebraic_step`, `exists_algebraic_approx` | `Specialize.lean` |
| The unit-square equations are rational relations between the coordinates of the points | `algebraicRealization_proof` | `Realization.lean` |
| Prop. 10, Step 1: pull back the laws on algebraic realizations within `1/(n+1)` and mix; the kernel is continuous | `finiteLaws_of_algLaws` | `AlgToReal.lean` |
| Prop. 10, Step 2: mix the laws on finite sets along an ultrafilter on the finite sets | `exists_preLaw` | `FiniteLaws.lean` |
| Prop. 10, Step 3: mix the translates with an invariant mean on `ℝ³`; exchange the colours with probability 1/2 | `exists_invariant_preLaw`, `isRadialLaw_of_preLaw` | `FiniteLaws.lean` |

* **Kolmogorov instead of Riesz–Markov.** The stationary law is built on the product
  σ-algebra of `ℝ³ → Bool` as a projective limit (Mathlib's `projectiveLimit`), not as a
  regular Borel measure on the compact product. Lemma 9 is not used.
* **The invariant measure of Proposition 8, Step 1 lives on colourings of all of `ℝ³`** and is invariant
  under all real translations and all rotations about the third axis. No orbit closure,
  Følner sequence or weak limit is used; the invariance comes from invariant means on the
  abelian groups `ℝ³` and `ℝ` (angles).
* **Step 2 of Proposition 8 has no Carathéodory argument.** The separation is between the
  compact convex set of correlation vectors and the *closure* of the convex set of radial
  vectors; the passage to an actual spectral measure is postponed to Step 3.
* **No transfer principle.** `exists_algebraic_approx` is proved by induction on the number of
  coordinates. Write the point as `(y, x)`. If `y` satisfies no polynomial equation over
  `ℚ[x]`, any rational `y'` near `y` will do. Otherwise take a polynomial `M` of least degree
  in `Y` with `M(x, y) = 0` and `M(x, Y) ≠ 0`. Its leading coefficient does not vanish at `x`,
  and `y` is a simple root of `M(x, Y)` because the derivative has smaller degree. So
  `M(x, Y)` changes sign at `y`, and `M(x', Y)` has a root `y'` near `y` when `x'` is near
  `x`. By pseudo-division every relation of `(y, x)` is, up to a power of the leading
  coefficient, a multiple of `M` plus a polynomial of smaller degree, whose coefficients must
  be relations of `x`. No real closed fields, primitive elements or transcendence bases are
  used.
* **Lemma 5 and Lemma 6 are not formalized as such.** The compactness half of Lemma 6 is not
  needed, because Proposition 8 starts from the given avoiding colouring. The half about
  algebraic coordinates is the theorem `algebraicRealization`, in the form with nearby points
  that Step 1 of Proposition 10 uses.

### How the rounding step of Theorem 12 is proved

About 1,500 lines (`BoundedL2.lean`, `SpinLaw.lean`, `SpinPoly.lean`, `ParityTest.lean`,
`ParityLimit.lean`, `MeasurableVersion.lean`). The proof follows the paper's Steps 1–7, with the
sigma field of Step 2 replaced by polynomial test functions.

| Step | Lean | File |
|---|---|---|
| Spins are unit vectors of `L²(P)` with `⟪s_x, s_y⟫ = K(x - y) + λ·1_{x=y}` | `inner_sH` | `SpinLaw.lean` |
| Step 1: averages of `N + 1` spins at distinct points within `1/(N + 1)` of `x` are Cauchy; `F_x` is their limit | `abs_inner_avgOf_sub_le`, `cauchySeq_avgH`, `FH` | `SpinLaw.lean` |
| `⟪F_x, F_y⟫ = K(x - y)`, residuals orthogonal with `‖r_x‖² = λ`, `|F_x| ≤ 1`, translation equivariance, `L²`-continuity | `inner_FH_FH`, `inner_FH_rH`, `inner_rH_rH`, `ae_abs_FH_le`, `shiftH_FH`, `continuous_FH` | `SpinLaw.lean` |
| Step 2: monomials `F_{x₁}⋯F_{x_k}` are `L²`-continuous in `(x₁, …, x_k)`, hence form a separable set | `continuous_toH_mono`, `isSeparable_monoSet` | `SpinPoly.lean` |
| Step 3: Bessel; `E[G r_x] = 0` for all `x`; a countable set `E` with `E[G s_x s_y] = E[G F_x F_y]` for `y - x ∉ E` | `countable_inner_rH`, `integral_mono_rb`, `exists_exceptional`, `exists_pair_identity` | `SpinPoly.lean` |
| Steps 4–5 at a fixed gadget: pointwise inequality, then the same inequality for `F` almost surely | `gadget_pointwise`, `ae_nonneg_of_forall_poly`, `gadget_test` | `ParityTest.lean` |
| Step 5, limit along gadgets converging to the square | `continuous_toH_six`, `ae_parity_base` | `ParityLimit.lean` |
| Step 6: the same square based at each corner, then `both_signs` | `six_flip_u`, `six_flip_v`, `six_flip_uv`, `ae_not_mono_sign` | `ParityLimit.lean` |
| Step 7: grid approximations, `limsup` version, almost sure convergence from summable mean squares, Tonelli | `measurable_gridF`, `ae_tendsto_zero_of_integral_sq_le`, `ae_version_eq`, `rounding_proof` | `MeasurableVersion.lean` |

* **No sigma field and no conditional expectations.** `G` ranges over `polyF P`, the algebra of
  functions generated by the `F_x`. "`E[s_x s_y | 𝒜] = F_x F_y`" becomes
  `E[G s_x s_y] = E[G F_x F_y]` for every such `G`. To pass from tested inequalities to almost
  sure ones, `ae_nonneg_of_forall_poly` tests a polynomial `Z` against the nonnegative
  polynomials `((2C - Z)/2C)^(2n)`.
* **Step 1 does not use that `K` is positive semidefinite.** `F_x` is defined directly as the
  limit of the averages; the Gram identities are computed from the averages.
* **Step 5 passes to the limit in `L²`**, where the cone of nonnegative functions is closed
  (Mathlib's order on `Lp`), rather than in `L¹`.
* **Step 7 needs no comparison of null sets of poses.** For a fixed triple `(x, a, b)` the
  Gram–Schmidt square of `(a, b)` at `x` is one fixed unit square, so Tonelli applies directly
  to the parametrisation used in `AvoidsAE`.

### How Lemma 4 is proved

About 1,500 lines. The proof follows the paper's Steps 1–5 with two differences.

| Step | Lean | File |
|---|---|---|
| The Haar frame law exists: Gram–Schmidt of three independent uniform points of the unit ball; linearly dependent triples are null | `gs3`, `ae_nondeg3`, `isHaarFrame_haarFrame` | `HaarFrameLaw.lean` |
| Null sets of poses in the sense of `AvoidsAE` are null for the Haar frame law | `haarFrame_ae_of_gramSchmidt` | `HaarFrameLaw.lean` |
| Archimedes: a coordinate of a uniform point of the sphere is uniform on `[-1, 1]` (moment recursion from rotation invariance, then Weierstrass) | `IsHaarFrame.moment_rec`, `IsHaarFrame.map_coord`, `IsHaarFrame.map_dot_frameVec_eq` | `Archimedes.lean` |
| A Lebesgue null set meets almost every sphere about the origin in a null set (rotation invariance of Lebesgue measure, polar coordinates) | `IsHaarFrame.radMass_ae_zero` | `SphereConv.lean` |
| The law of `p a + q b` for independent Haar frames is absolutely continuous | `IsHaarFrame.sum_absolutelyContinuous`, `IsHaarFrame.cornerMeasure_conv_absolutelyContinuous` | `SphereConv.lean` |
| If `K(S − x) ≥ δ` for almost every `x ∈ S` and `S` is small in a ball, then `S` is null in a smaller ball | `null_of_small` | `SphereConv.lean` |
| Steps 1–3, continuity of translation in L¹, chaining, conclusion | `one_step`, `exists_diffSet_small`, `ae_eq_translate`, `lemma4_of_theorem3` | `Lemma4.lean` |

* **Step 4** does not compute the density of `K * K`. By left invariance `p a + q b` has the
  law of `p (a + q b)`, a uniformly rotated vector whose squared length is an affine function
  of a matrix entry of `q`, which is uniform on an interval by Archimedes' theorem. Absolute
  continuity then follows from the fact about spheres and null sets in the table.
* **Step 6** does not show that the colouring is almost everywhere constant by continuity and
  connectedness. Instead, small translations are chained: `c (x + y) = c x` for almost every
  `x` in the unit ball, for every `y` with `‖y‖ ≤ 2`, which already makes almost every unit
  square based in the unit ball monochromatic for a fixed orientation.

### How the harmonic expansion is proved

Mathlib has no spherical harmonics, so the proof is self-contained (about 1,700 lines). It
does not follow the textbook route through the addition theorem.

| Step | Lean | File |
|---|---|---|
| The Haar frame law is also right invariant (unimodularity of O(3), by the transpose and Tonelli) | `IsHaarFrame.map_transp`, `IsHaarFrame.map_act` | `FrameAction.lean` |
| Completing unit vectors to coordinate frames; the law of one vector | `exists_coordFrame_pair`, `rotCoordFrame`, `IsHaarFrame.measurePreserving_frameVec` | `FrameLaw.lean` |
| Zonal mean value property: the mean of a harmonic homogeneous `H` of degree `m` over the circle of latitude `z` is `H(pole) · P_m(z)` | `circ_Dθ`, `harmonic_key`, `circ_harmonic_step`, `circ_harmonic` | `HarmonicPoly.lean` |
| Harmonic polynomials are invariant under orthogonal substitutions | `pderiv_subst`, `lap_subst`, `circ_harmonic_frame` | `HarmonicSubst.lean` |
| Fischer decomposition: every polynomial is a combination of `r^{2k} Y`, `Y` harmonic homogeneous | `lap_rsq_pow_mul`, `fischer`, `mem_span_harmSet` | `HarmonicSubst.lean` |
| Funk–Hecke for polynomials: `∫ P(p a) Q(p b) dρ = P_m(a·b) ∫ P Q` for `Q` harmonic of degree `m` | `IsHaarFrame.funkHecke_poly` | `FunkHecke.lean` |
| `P_l ≠ P_m` somewhere on `[-1, 1]` for `l ≠ m` | `degree_legendrePoly`, `exists_legendre_ne` | `LegendrePoly.lean` |
| Polynomials are dense in L² of the sphere (Stone–Weierstrass); spherical harmonics are total | `exists_poly_near`, `IsHaarFrame.denseRange_polyL2`, `IsHaarFrame.iSup_harmL2` | `SphereL2.lean` |
| Funk–Hecke in L², orthogonality of different degrees, Hilbert sum, the expansion | `inner_pull_harm`, `harmL2_inner_eq_zero`, `hasSum_harmProj`, `harmonicExpansion` | `Expansion.lean` |

The zonal mean value property is proved without coefficients or zonal harmonics: with
`D = x₁∂₂ − x₂∂₁`, the circle mean of `D F` vanishes for every polynomial `F`; for harmonic
homogeneous `H`, Euler's identity turns `D²H` into a combination of `H`, `∂₀H`, `∂₀²H`, which
gives `m² ⟨H⟩ = (2m − 1) z ⟨∂₀H⟩ − ⟨∂₀²H⟩`, and this is Bonnet's recurrence.
Orthogonality of different degrees is obtained from Funk–Hecke applied on both sides, not from
Green's formula.

## Formalization choices to review

These are modelling decisions made in stating Theorem 3, Lemma 4, Theorem 12, Propositions 8
and 10 and Lemma 7. None of them affects what `monochromatic_unit_square` says: its statement
uses only Mathlib's Euclidean space, norm and inner product, and Lean checks its proof. They
matter if you want to read the intermediate theorems as formal versions of the paper's numbered
statements, and that is where a mis-statement could hide.

1. **Colours** are `Bool`; spins are `spin b = ±1`.
2. **Legendre polynomials** are defined by Bonnet's recurrence (`legendre z l`), not linked to
   a Mathlib definition. The argument `1/√2` is handled as any real `s` with `s ^ 2 = 1/2`.
3. **Null sets of poses** (`AvoidsAE`). The paper uses Lebesgue × Haar on ℝ³ × SO(3). Here a
   pose is a triple `(x, a, b) ∈ (ℝ³)³` with Lebesgue measure, and the square's sides are the
   Gram–Schmidt orthonormalisation of `(a, b)` (`IsGramSchmidt`). The two notions of null set
   agree because the law of the Gram–Schmidt pair is equivalent to the rotation-invariant one.
   The direction used by Lemma 4 is proved (`haarFrame_ae_of_gramSchmidt`); the converse is
   not, and the proof of `rounding` does not need it.
4. **Random rotations** (`IsHaarFrame`). A Haar-random rotation is represented by a
   probability measure on triples of vectors, concentrated on orthonormal triples and
   invariant under all linear isometries (so O(3), not SO(3)). Theorem 3 is stated for every
   such measure. Invariance on the right is proved from this (`IsHaarFrame.map_act`), and such
   a measure exists (`isHaarFrame_haarFrame`).
5. **Theorem 3** is stated about the origin for one colouring `c` restricted to the spheres of
   radius 1 and √2, which is equivalent to the paper's pair `f₁, f₂`.
6. **The stationary law** (`IsRadialLaw`) is a measure on the product σ-algebra of
   `ℝ³ → Bool`, not a regular Borel measure on the compact product. The spectral measure `ν`
   is the part on `[0, ∞)`, of mass at most 1; the mass at `t = ∞` is `1 - ν(ℝ)`.
   The proof of `rounding` uses the avoidance, translation invariance, the pair correlations and
   `ν(ℝ) ≤ 1`; it does not use invariance under exchanging the colours or `ν(-∞, 0) = 0`.
7. **Lemma 7** (`Lemma7`) is stated for laws on colourings of `K³` with the product
   σ-algebra. See "Lemma 7 is proved" above for how each clause renders the paper's statement.
   It is no longer an assumption.

## Differences from the paper

* **Lemma 11 uses a rational parametrisation** of Figure 9: with `s² + c² = 1`,
  `U = (-mc², msc)`, `V = (ms², msc)`, `W = (-mc², 3msc)`, `X = (m(s² - c²), 2msc)` in the
  `(B, n)`-plane, giving `d = 4msc·n`. The second side of each square is `b₀ = H × a`.
* **Lemma 11's genericity is weaker than stated in the paper.** `lemma11` gives `d ∉ E` and
  `u, v, u ± v ∉ E` for each gadget square, which is what Step 5 of Theorem 12 uses. It does
  not cover displacements between vertices of different squares, because the generic rotation
  is taken about the `A`-axis only.
* The twelve squares are indexed by `Fin 3 × Bool × Bool` (rectangle, two signs).
* **Theorem 12 is proved without the sigma field `𝒜`** (see "How the rounding step of
  Theorem 12 is proved" above): polynomial test functions replace conditional expectations,
  and the limit in Step 5 is taken in `L²`.
* **The Borel colouring** is `x ↦ decide (0 ≤ F̃(ω, x))` for one good sample `ω`, where `F̃` is
  the `limsup` of the grid approximations; zero is given the colour `true`.

## Building

Lean `v4.36.0` and Mathlib `v4.36.0` are pinned in `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get    # prebuilt Mathlib
lake build
```

Expected output: success, with no `declaration uses sorry` warning. Some files (those under
`UnitSquare/OAI/` and `MeanMeasure.lean`) import all of Mathlib, so use the prebuilt cache.

To check the axioms, put this in a file and run `lake env lean` on it:

```lean
import UnitSquare

#print axioms UnitSquare.monochromatic_unit_square
-- 'UnitSquare.monochromatic_unit_square' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Do not run `lake clean` unless you want to rebuild Mathlib: with this Lake version it also
deletes the build of the dependencies.

`scripts/gen_tables.py` regenerates `LegendreTables.lean` and `CertificateCases.lean` using
exact rational arithmetic. The script only supplies numbers; Lean checks every line.

### How this was checked

<!-- CHECK-BEGIN -->
On 9 December 2026, in a sandbox that could not reach the Mathlib cache, so that Mathlib had to
be compiled from source:

* `lake build` of the whole project succeeded with no `sorry` warning, and
  `#print axioms UnitSquare.monochromatic_unit_square` printed the three standard axioms.
* **Caveat for this copy.** At that time about 6,800 of Mathlib's 8,700 modules were compiled.
  The eight files that say `public import Mathlib` were therefore compiled with an explicit
  list of those 6,800 modules in its place. This archive has the plain `import Mathlib`. The
  missing modules belong to areas the proof does not use, so I expect no difference, but this
  exact configuration had not been built when the archive was made.
<!-- CHECK-END -->

## Files

| File | Contents |
|---|---|
| `Legendre.lean` | Bonnet recurrence, energy monotonicity, `\|P_l\| ≤ 1`, tail bound |
| `LegendreTables.lean` | generated: `P_l(z)` for `l ≤ 16` at `1/2, 0, 3/4, ±1/√2` |
| `CertificateCases.lean` | generated: `H_l` positive definite and `det H_l` for `l ≤ 15` |
| `Certificate.lean` | `certificate`: `H_l` positive definite for all `l` |
| `TwoSphere.lean` | `lp_bound`, `GramData`, `GramData.triple_bound` |
| `Signs.lean` | identities for three and four signs |
| `Parity.lean` | mod-2 identities behind Lemma 11, counting step |
| `Rounding.lean` | the algebra of Step 6 of Theorem 12 |
| `GadgetCoord.lean`, `GadgetRect.lean`, `Gadget.lean` | Lemma 11 in frame coordinates |
| `GadgetSpace.lean` | Lemma 11 in inner product spaces and in ℝ³ |
| `Defs.lean` | `E3`, `Mono`, `Avoids`, `IsGramSchmidt`, `AvoidsAE` |
| `Main.lean` | Theorem 1 from Lemma 4 and Theorem 12 |
| `Theorem3.lean` | `IsHaarFrame`, `HarmonicExpansion`, Theorem 3 |
| `Part2.lean` | `IsRadialLaw`, `StationaryLaw`, `Rounding` |
| `Steps.lean` | pointwise steps of Lemma 4 and Theorem 12 |
| `Conditional.lean` | Theorem 1 from four propositions (all of them now proved) |
| `FrameAction.lean` | products and transposes of frames, right invariance of the Haar frame law |
| `FrameLaw.lean` | coordinate frames, the law of one vector of a Haar frame |
| `HarmonicPoly.lean` | Laplacian, circle means, the zonal mean value property |
| `HarmonicSubst.lean` | orthogonal substitutions, Fischer decomposition |
| `FunkHecke.lean` | polynomials as functions on ℝ³, Funk–Hecke for polynomials |
| `LegendrePoly.lean` | Legendre polynomials as polynomials of degree `l` |
| `SphereL2.lean` | L² of the sphere, density of polynomials, spherical harmonics |
| `Expansion.lean` | Funk–Hecke in L², orthogonality, `harmonicExpansion` |
| `HaarFrameLaw.lean` | Gram–Schmidt for three vectors, existence of the Haar frame law |
| `Archimedes.lean` | a coordinate of a uniform point of the sphere is uniform on `[-1, 1]` |
| `SphereConv.lean` | spheres and null sets, absolute continuity of `K * K`, `null_of_small` |
| `Lemma4.lean` | Lemma 4 given Theorem 3 |
| `BoundedL2.lean` | bounded measurable functions as vectors of `L²`; products of `L²`-continuous bounded families |
| `SpinLaw.lean` | Theorem 12, Step 1: spins, the kernel `K`, the continuous part `F`, residuals, translations |
| `SpinPoly.lean` | Theorem 12, Steps 2–3: monomials, Bessel, the exceptional set, the pair identity |
| `ParityTest.lean` | Theorem 12, Steps 4–5 at a fixed gadget |
| `ParityLimit.lean` | Theorem 12, Steps 5–6: the parity inequality and both signs |
| `MeasurableVersion.lean` | Theorem 12, Step 7: the jointly measurable version; `rounding_proof` |
| `Means.lean` | means on bounded functions, limits along ultrafilters, invariant means on commutative groups |
| `Mixture.lean` | a mean of laws of random colourings is a law (Kolmogorov extension) |
| `FiniteLaws.lean` | Proposition 10, Steps 2–5: from laws on finite sets to a stationary law |
| `AlgToReal.lean` | `IsAlgPt`, `AlgLaws`, `AlgebraicRealization`; Proposition 10, Step 1 |
| `InvariantLaw.lean` | rotations about the third axis, avoiding laws, the invariant law |
| `WeakLimit.lean` | weak compactness of spectral measures on `[0, ∞]` |
| `PairCorrelations.lean` | `RotationAveraging` (Lemma 7 for colourings of `ℝ³`); Proposition 8 |
| `Lemma7.lean` | `algPts`, `Lemma7` (Lemma 7 as stated in the paper); `rotationAveraging_of_lemma7` |
| `Specialize.lean` | algebraic points with the same rational relations as a real point (`exists_algebraic_approx`) |
| `Realization.lean` | algebraic realizations of finite configurations (`algebraicRealization_proof`) |
| `RotationAverage.lean` | Lemma 7, last step: the Haar average of a plane wave; from algebraic rotations to all rotations |
| `MeanMeasure.lean` | averaging the push-forwards of a measure with a mean (Riesz–Markov) |
| `DualK3.lean` | the dual group of `K³`: restrictions, rotation actions, continuous characters |
| `SpinSpectrum.lean` | Bochner's theorem for the pair correlation (`spinMeasure`) |
| `Wild.lean` | Lemma 16 of Hoff, Hu and Liu, from the uniqueness theorem |
| `Lemma7Proof.lean` | Lemmas 17 and 18 and Theorem 19 of Hoff, Hu and Liu: `lemma7_proof : Lemma7` |
| `OAI/PlaneSpectrum/` (16 files), `OAI/CompactFactors/` (14 files) | from `openai/math`: the uniqueness theorem `finite_wild_fourier` and what it needs; spectral calculus for commuting unitary operators |
| `Reduction.lean` | Theorem 3, Lemma 4, Theorem 1 for Borel colourings, `rounding`, Theorem 1 from Lemma 7 |
| `Blueprint.lean` | Lemma 7 and Theorem 1 |

## Sources and licence

* `UnitSquare/OAI/` (30 files) is taken from the `openai/math` repository
  (https://github.com/openai/math, commit `231fff3d84657fd4e36282e32c099d048bbe6b68`), which
  is under the Apache License 2.0. A copy of the licence is in `UnitSquare/OAI/LICENSE`. The
  header of each file names the original file and lists the changes made here. The files keep
  their original namespaces (`OAI.…`).
* The proof of Lemma 7 in `DualK3.lean`, `SpinSpectrum.lean`, `Wild.lean`, `MeanMeasure.lean`,
  `RotationAverage.lean` and `Lemma7Proof.lean` follows Section 2 of Hoff, Hu and Liu,
  arXiv:2611.14131.
* The identification of Hilbert-sum coefficients with orthogonal projections in
  `hasSum_harmProj` follows `harmonicHilbertSum_coefficient` in the same repository.
* No other code is taken from elsewhere.
