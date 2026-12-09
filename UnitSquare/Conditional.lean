module

public import UnitSquare.Theorem3
public import UnitSquare.Part2

/-!
# Theorem 1 from four analytic statements

Theorem 1 follows from the four propositions

* `HarmonicExpansion`  – Lemma 2 and Step 3 of Theorem 3 (spherical harmonics, Funk–Hecke);
* `TwoSphereInequality → NoMeasurableAvoider` – Lemma 4, given Theorem 3;
* `StationaryLaw`      – Proposition 10 (via the Hoff–Hu–Liu rotation-averaging theorem);
* `Rounding`           – Theorem 12, Steps 1–7.

No `sorry` and no axioms beyond Lean's standard three are used.

Three of the four are now theorems: `HarmonicExpansion` is proved in
`UnitSquare/Expansion.lean` (`UnitSquare.harmonicExpansion`), Lemma 4 in
`UnitSquare/Lemma4.lean` (`UnitSquare.lemma4_of_theorem3`), and `Rounding` in
`UnitSquare/MeasurableVersion.lean` (`UnitSquare.rounding_proof`).  `UnitSquare/Reduction.lean`
restates the theorem below with the one remaining hypothesis, `StationaryLaw`
(`UnitSquare.monochromatic_unit_square_of_stationaryLaw`), and derives `StationaryLaw` from
Lemma 7 of the paper (`UnitSquare.stationaryLaw_of_lemma7`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- **Theorem 1, conditionally on the four analytic inputs.** -/
theorem monochromatic_unit_square_of (hexp : HarmonicExpansion)
    (h4 : TwoSphereInequality → NoMeasurableAvoider) (h10 : StationaryLaw) (hround : Rounding)
    (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  exists_mono_unit_square_of (h4 (twoSphereInequality_of_expansion hexp))
    (avoiderGivesMeasurableAvoider_of h10 hround) c

end UnitSquare
