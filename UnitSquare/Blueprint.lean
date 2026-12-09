module

public import UnitSquare.Reduction
public import UnitSquare.Steps
public import UnitSquare.Lemma7Proof

/-!
# Theorem 1

The final statements of the paper, with no hypothesis left open.

`lemma7 : Lemma7` (stated in `UnitSquare/Lemma7.lean`) is Lemma 7 of the paper: the
rotation-averaging theorem of Hoff, Hu and Liu (arXiv:2611.14131, Theorem 19), for the
two-letter alphabet and the spin as the only observable.  The paper cites it; here it is proved
(`UnitSquare.lemma7_proof`, in `UnitSquare/Lemma7Proof.lean`).  That proof rests on the
uniqueness theorem for rotation-invariant measures on the dual of the algebraic plane, whose
Lean proof is taken from the `openai/math` repository (the files under `UnitSquare/OAI/`).

The rest of the paper's argument: Theorem 3 (`UnitSquare.theorem3`), Lemma 4
(`UnitSquare.lemma4`), Theorem 1 for Borel colourings
(`UnitSquare.monochromatic_unit_square_of_measurable`), the algebraic realizations for which
the paper uses the transfer principle for real closed fields
(`UnitSquare.algebraicRealization`), Proposition 8 from Lemma 7
(`UnitSquare.algLaws_of_lemma7`), Proposition 10 from Proposition 8
(`UnitSquare.stationaryLaw_of_prop8`), Lemma 11 (`UnitSquare.lemma11`), the rounding Steps 1–7
of Theorem 12 (`UnitSquare.rounding`), and the passage to Theorem 1.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- **Lemma 7**: the rotation-averaging theorem of Hoff, Hu and Liu (arXiv:2611.14131,
Theorem 19).  Proved in `UnitSquare/Lemma7Proof.lean`. -/
theorem lemma7 : Lemma7 := lemma7_proof

/-- The rotation-averaging theorem in the form for colourings of `ℝ³`. -/
theorem rotationAveraging : RotationAveraging := rotationAveraging_of_lemma7 lemma7

/-- **Proposition 8.**  Its proof from Lemma 7 is the theorem `algLaws_of_lemma7`. -/
theorem algLaws : AlgLaws := algLaws_of_lemma7 lemma7

/-- **Proposition 10.**  Its proof from Proposition 8 is the theorem `stationaryLaw_of_prop8`. -/
theorem prop10 : StationaryLaw := stationaryLaw_of_prop8 algLaws

/-- **Theorem 12.**  Steps 1–7 of its proof are the theorem `rounding`. -/
theorem theorem12 : AvoiderGivesMeasurableAvoider :=
  theorem12_of_stationaryLaw prop10

/-- **Theorem 1.**  Every two-colouring of Euclidean three-space contains a monochromatic unit
square: for every `c : ℝ³ → Bool` there are a point `x` and orthonormal vectors `u, v` such
that `c x = c (x + u) = c (x + v) = c (x + u + v)`. -/
theorem monochromatic_unit_square (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_stationaryLaw prop10 c

/-- **Theorem 1** for maps into an arbitrary two-element set. -/
theorem monochromatic_unit_square' {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    (c : E3 → α) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  exists_mono_unit_square_of' lemma4 theorem12 hα c

end UnitSquare
