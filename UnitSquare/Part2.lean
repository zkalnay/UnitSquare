module

public import UnitSquare.Main
public import UnitSquare.GadgetSpace
public import UnitSquare.Rounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Part (ii) of the proof: from an arbitrary colouring to a Borel colouring

Sections 4 and 5 of the paper derive Theorem 12 in two stages.

1. **Proposition 10** (using Lemmas 6, 7, 9 and Proposition 8; Lemma 7 is the
   rotation-averaging theorem of Hoff, Hu and Liu).  If some colouring avoids every unit
   square, there is a *stationary law* on colourings: a probability measure on `ℝ³ → Bool`
   which avoids each fixed unit square almost surely, is invariant under translations and
   under exchanging the colours, and whose pair correlations are radial of the form
   `E[s_x s_y] = ∫ sinc(t |x - y|) dν(t)`.
2. **Theorem 12** proper (using Lemma 11 and the algebra of Step 6).  From such a law one
   extracts a Borel colouring avoiding almost every unit square.

This file states both stages as propositions (`StationaryLaw`, `Rounding`) and proves that
they give Theorem 12 in the form needed by `UnitSquare.exists_mono_unit_square_of`.

`Rounding` is proved in `UnitSquare/MeasurableVersion.lean` (`UnitSquare.rounding_proof`).
`StationaryLaw` is proved from Lemma 7 of the paper, the rotation-averaging theorem of Hoff,
Hu and Liu (`UnitSquare.stationaryLaw_of_lemma7` in `UnitSquare/Reduction.lean`); Lemma 7
itself (`UnitSquare.Lemma7`) is not proved.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- The conclusion of **Proposition 10**: `P` is a law of random colourings `ω : ℝ³ → Bool`
(spins `s_x = spin (ω x)`), and `ν` is the part on `[0, ∞)` of the spectral measure of
Proposition 8; the mass `λ = 1 - ν(ℝ)` sits at `t = ∞`, where the kernel vanishes.

The measure `P` lives on the product σ-algebra of `ℝ³ → Bool`.  (The paper constructs a
regular Borel measure on the compact product; all later arguments only involve events that
depend on countably many coordinates.) -/
structure IsRadialLaw (P : Measure (E3 → Bool)) (ν : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every fixed unit square is almost surely not monochromatic. -/
  avoids : ∀ x u v : E3, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → ∀ᵐ ω ∂P, ¬Mono ω x u v
  /-- The law is invariant under every translation. -/
  translate : ∀ t : E3, P.map (fun ω x => ω (x + t)) = P
  /-- The law is invariant under exchanging the two colours. -/
  swap : P.map (fun ω x => !ω x) = P
  /-- The spectral measure is carried by `[0, ∞)`. -/
  nonneg : ν (Set.Iio 0) = 0
  /-- The spectral measure has mass at most one. -/
  mass_le_one : ν Set.univ ≤ 1
  /-- Pair correlations: `E[s_x s_y] = C(|x - y|)` with `C(h) = ∫ sinc(t h) dν(t)`. -/
  corr : ∀ x y : E3, x ≠ y →
    ∫ ω, spin (ω x) * spin (ω y) ∂P = ∫ t, Real.sinc (t * dist x y) ∂ν

/-- **Proposition 10** as a proposition: an avoiding colouring yields a stationary law with
radial pair correlations.  Its proof in the paper rests on the rotation-averaging theorem of
Hoff–Hu–Liu (Lemma 7), on compactness and transfer to real algebraic points (Lemma 6), on
Proposition 8 and on the Riesz–Markov theorem (Lemma 9). -/
def StationaryLaw : Prop :=
  (∃ c : E3 → Bool, Avoids c) → ∃ (P : Measure (E3 → Bool)) (ν : Measure ℝ), IsRadialLaw P ν

/-- **Theorem 12, Steps 1–7** as a proposition: a stationary law with radial pair
correlations can be rounded to a Borel colouring avoiding almost every unit square.  The proof
in the paper splits each spin into an `L²`-continuous part `F_x` and a white-noise part, and
colours by the sign of `F`; it uses `UnitSquare.lemma11` (Step 5) and
`UnitSquare.both_signs` (Step 6).  Proved as `UnitSquare.rounding_proof`. -/
def Rounding : Prop :=
  (∃ (P : Measure (E3 → Bool)) (ν : Measure ℝ), IsRadialLaw P ν) →
    ∃ c : E3 → Bool, Measurable c ∧ AvoidsAE c

/-- Proposition 10 and the rounding step give Theorem 12. -/
theorem avoiderGivesMeasurableAvoider_of (h10 : StationaryLaw) (hround : Rounding) :
    AvoiderGivesMeasurableAvoider :=
  fun h => hround (h10 h)

end UnitSquare
