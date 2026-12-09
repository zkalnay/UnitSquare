module

public import UnitSquare.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# Theorem 1, assuming its two halves

The proof of Theorem 1 has two parts (Figure 2 of the paper):

* **Lemma 4** (Sections 2–3): no Borel colouring avoids almost every unit square;
* **Theorem 12** (Sections 4–5): an arbitrary colouring avoiding every unit square yields a
  Borel colouring avoiding almost every unit square.

This file states both as propositions and proves that together they imply Theorem 1.
No `sorry` is used here: the two halves are hypotheses.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnitSquare

/-- **Lemma 4** as a proposition: there is no Borel two-colouring of `ℝ³` for which the
monochromatic unit squares have measure zero in the space of poses. -/
def NoMeasurableAvoider : Prop :=
  ¬∃ c : E3 → Bool, Measurable c ∧ AvoidsAE c

/-- **Theorem 12** as a proposition: if some two-colouring of `ℝ³` avoids every monochromatic
unit square, then there is a Borel two-colouring for which the monochromatic unit squares form
a null set of poses. -/
def AvoiderGivesMeasurableAvoider : Prop :=
  (∃ c : E3 → Bool, Avoids c) → ∃ c : E3 → Bool, Measurable c ∧ AvoidsAE c

/-- **Theorem 1, conditionally.**  Lemma 4 and Theorem 12 imply that every two-colouring of
`ℝ³` has a monochromatic unit square. -/
theorem exists_mono_unit_square_of (h4 : NoMeasurableAvoider)
    (h12 : AvoiderGivesMeasurableAvoider) (c : E3 → Bool) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x := by
  by_contra h
  exact h4 (h12 ⟨c, fun x u v hu hv huv hm => h ⟨x, u, v, hu, hv, huv, hm⟩⟩)

/-- The same for colourings with values in an arbitrary two-element type. -/
theorem exists_mono_unit_square_of' (h4 : NoMeasurableAvoider)
    (h12 : AvoiderGivesMeasurableAvoider) {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    (c : E3 → α) :
    ∃ x u v : E3, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      c (x + u) = c x ∧ c (x + v) = c x ∧ c (x + u + v) = c x := by
  classical
  have e : α ≃ Bool := Fintype.equivOfCardEq (by rw [hα, Fintype.card_bool])
  obtain ⟨x, u, v, hu, hv, huv, h1, h2, h3⟩ :=
    exists_mono_unit_square_of h4 h12 (fun y => e (c y))
  exact ⟨x, u, v, hu, hv, huv, e.injective h1, e.injective h2, e.injective h3⟩

end UnitSquare
