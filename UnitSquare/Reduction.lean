module

public import UnitSquare.Expansion
public import UnitSquare.Conditional
public import UnitSquare.Lemma4
public import UnitSquare.MeasurableVersion
public import UnitSquare.AlgToReal
public import UnitSquare.PairCorrelations
public import UnitSquare.Realization
public import UnitSquare.Lemma7

/-!
# Theorem 3, Lemma 4, Theorem 12 (rounding), and Theorem 1 from Proposition 10

* With the spherical harmonic expansion proved (`harmonicExpansion`), Theorem 3 of the paper
  holds without any unproved input, and so does Lemma 4 (`lemma4`).  In particular Theorem 1 is
  proved for Borel colourings (`monochromatic_unit_square_of_measurable`).
* Steps 1–7 of Theorem 12 are proved (`rounding`): a stationary law with radial pair
  correlations can be rounded to a Borel colouring avoiding almost every unit square.  With
  Lemma 4 this shows that no such law exists (`not_exists_isRadialLaw`).
* Hence Theorem 1 for arbitrary colourings follows from Proposition 10 alone
  (`monochromatic_unit_square_of_stationaryLaw`).
* Proposition 10 in turn is proved from Proposition 8 (`AlgLaws`): `stationaryLaw_of_prop8`.
  Its Step 1 uses algebraic realizations of finite configurations (`algebraicRealization`),
  for which the paper invokes the transfer principle for real closed fields; here they are
  obtained from the elementary theorem `exists_algebraic_approx`.
* Proposition 8 is proved from the rotation-averaging theorem of Hoff, Hu and Liu, which is
  Lemma 7 of the paper (`Lemma7`): `algLaws_of_rotationAveraging`, applied to the form
  `RotationAveraging` for colourings of `ℝ³`, which follows from `Lemma7` by restricting
  colourings to the algebraic points (`rotationAveraging_of_lemma7`).
* So Theorem 1 follows from the single external statement `Lemma7`
  (`monochromatic_unit_square_of_lemma7`).

Nothing in this file uses `sorry`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- **Theorem 3 (the two-sphere inequality).**  Let `ρ` be the law of a Haar-random frame
`p = (R e₁, R e₂, R e₃)` and `c` a Borel two-colouring of `ℝ³`.  If almost surely neither the
unit square inscribed in the unit sphere nor the one inscribed in the sphere of radius `√2`
(both with sides `R e₁, R e₂`) is monochromatic, then with probability at least `1/5917` the
three points `R e₁`, `R e₂`, `R e₁ + R e₂` have the same colour. -/
theorem theorem3 {ρ : Measure (E3 × E3 × E3)} (hρ : IsHaarFrame ρ) {c : E3 → Bool}
    (hc : Measurable c)
    (h₁ : ∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (1 / √2 : ℝ) • p.2.2) p.1 p.2.1)
    (h₂ : ∀ᵐ p ∂ρ,
      ¬Mono c (-(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2.1 + (√(3 / 2) : ℝ) • p.2.2) p.1 p.2.1) :
    ENNReal.ofReal (1 / 5917) ≤ ρ {p | c p.1 = c p.2.1 ∧ c p.2.1 = c (p.1 + p.2.1)} :=
  theorem3_of_expansion harmonicExpansion hρ hc h₁ h₂

/-- **Theorem 3** in the packaged form used by Lemma 4. -/
theorem twoSphereInequality : TwoSphereInequality :=
  twoSphereInequality_of_expansion harmonicExpansion

/-- **Theorem 1, conditionally on the three remaining analytic inputs** (Lemma 4 given
Theorem 3, Proposition 10, and the rounding step of Theorem 12). -/
theorem monochromatic_unit_square_of_three
    (h4 : TwoSphereInequality → NoMeasurableAvoider) (h10 : StationaryLaw) (hround : Rounding)
    (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of harmonicExpansion h4 h10 hround c

/-- **Lemma 4.**  There is no Borel two-colouring of `ℝ³` for which the monochromatic unit
squares have measure zero in the space of poses. -/
theorem lemma4 : NoMeasurableAvoider := lemma4_of_theorem3 twoSphereInequality

/-- **Theorem 1 for Borel colourings.**  Every Borel two-colouring of Euclidean three-space
contains a monochromatic unit square. -/
theorem monochromatic_unit_square_of_measurable {c : E3 → Bool} (hc : Measurable c) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x := by
  by_contra h
  exact lemma4 ⟨c, hc, Avoids.avoidsAE fun x u v hu hv huv hm => h ⟨x, u, v, hu, hv, huv, hm⟩⟩

/-- **Theorem 1, conditionally on two inputs** (Proposition 10 and the rounding step of
Theorem 12; the latter is now the theorem `rounding`). -/
theorem monochromatic_unit_square_of_two (h10 : StationaryLaw) (hround : Rounding)
    (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_three lemma4_of_theorem3 h10 hround c

/-- **Theorem 12, Steps 1–7.**  A stationary law of random colourings with radial pair
correlations, avoiding every fixed unit square almost surely, can be rounded to a Borel
colouring for which the monochromatic unit squares form a null set of poses. -/
theorem rounding : Rounding := rounding_proof

/-- **Theorem 12, given Proposition 10.**  If some two-colouring avoids every monochromatic
unit square, there is a Borel two-colouring avoiding almost every unit square. -/
theorem theorem12_of_stationaryLaw (h10 : StationaryLaw) : AvoiderGivesMeasurableAvoider :=
  avoiderGivesMeasurableAvoider_of h10 rounding

/-- The conclusion of Proposition 10 is contradictory: by Theorem 12 (rounding) and Lemma 4
there is no stationary law with radial pair correlations which avoids every fixed unit square
almost surely. -/
theorem not_exists_isRadialLaw :
    ¬∃ (P : Measure (E3 → Bool)) (ν : Measure ℝ), IsRadialLaw P ν :=
  fun hex => lemma4 (rounding hex)

/-- **Theorem 1, conditionally on Proposition 10**, the only statement of the paper not proved
here. -/
theorem monochromatic_unit_square_of_stationaryLaw (h10 : StationaryLaw) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_two h10 rounding c

/-- **Algebraic realizations.**  A finite set of points of `ℝ³` can be moved by less than `ε`
to points with real algebraic coordinates so that all its unit squares stay unit squares.  The
paper derives this from the transfer principle for real closed fields (Lemma 6 and Step 1 of
Proposition 10); here it is proved directly (`exists_algebraic_approx`). -/
theorem algebraicRealization : AlgebraicRealization := algebraicRealization_proof

/-- **Proposition 10, given Proposition 8.** -/
theorem stationaryLaw_of_prop8 (hA : AlgLaws) : StationaryLaw :=
  stationaryLaw_of_algLaws hA algebraicRealization

/-- **Theorem 1, conditionally on Proposition 8.** -/
theorem monochromatic_unit_square_of_algLaws (hA : AlgLaws) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_stationaryLaw (stationaryLaw_of_prop8 hA) c

/-- **Theorem 1, conditionally on the rotation-averaging theorem** in the form for colourings
of `ℝ³` used in the proof of Proposition 8. -/
theorem monochromatic_unit_square_of_rotationAveraging (hRA : RotationAveraging)
    (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_algLaws (algLaws_of_rotationAveraging hRA) c

/-- **Proposition 8, conditionally on Lemma 7.** -/
theorem algLaws_of_lemma7 (h7 : Lemma7) : AlgLaws :=
  algLaws_of_rotationAveraging (rotationAveraging_of_lemma7 h7)

/-- **Proposition 10, conditionally on Lemma 7.** -/
theorem stationaryLaw_of_lemma7 (h7 : Lemma7) : StationaryLaw :=
  stationaryLaw_of_prop8 (algLaws_of_lemma7 h7)

/-- **Theorem 1, conditionally on Lemma 7 of the paper**, the rotation-averaging theorem of
Hoff, Hu and Liu.  This is the only statement of the paper's argument not proved here. -/
theorem monochromatic_unit_square_of_lemma7 (h7 : Lemma7) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x :=
  monochromatic_unit_square_of_stationaryLaw (stationaryLaw_of_lemma7 h7) c

/-- With everything else proved, Proposition 10 is *equivalent* to the non-existence of an
avoiding colouring, i.e. to Theorem 1.  (This is unavoidable in a proof by contradiction: the
last missing step of the reductio carries the whole statement.) -/
theorem stationaryLaw_iff : StationaryLaw ↔ ¬∃ c : E3 → Bool, Avoids c :=
  ⟨fun h10 hex => not_exists_isRadialLaw (h10 hex), fun hno hex => absurd hex hno⟩

end UnitSquare
