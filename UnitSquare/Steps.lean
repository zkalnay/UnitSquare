module

public import UnitSquare.GadgetSpace
public import UnitSquare.Signs

/-!
# Deterministic steps of Lemma 4 and Theorem 12

Two pointwise arguments of the paper that involve only finitely many colours:

* `translate_corner_changes` — Step 3 of Lemma 4 (Figure 6): if `c x ≠ c (x + h)`, the triple
  `x + u, x + v, x + u + v` is monochromatic and neither the square at `x` nor its translate
  at `x + h` is monochromatic, then the colouring changes under translation by `h` at one of
  the three other corners.
* `exists_balanced_square` — Step 5 of Theorem 12: in the gadget of Lemma 11, if the two
  endpoints have different colours and no gadget square is monochromatic, then some gadget
  square is split two-to-two.
-/

@[expose] public section

namespace UnitSquare

/-- **Lemma 4, Step 3** (pointwise part). -/
theorem translate_corner_changes {c : E3 → Bool} {x h u v : E3} (hxh : c x ≠ c (x + h))
    (htriple : c (x + u) = c (x + v) ∧ c (x + v) = c (x + u + v)) (hx : ¬Mono c x u v)
    (hxh' : ¬Mono c (x + h) u v) :
    c (x + u) ≠ c (x + h + u) ∨ c (x + v) ≠ c (x + h + v) ∨
      c (x + u + v) ≠ c (x + h + u + v) := by
  by_contra hcon
  have h1 : c (x + u) = c (x + h + u) := by by_contra h'; exact hcon (Or.inl h')
  have h2 : c (x + v) = c (x + h + v) := by by_contra h'; exact hcon (Or.inr (Or.inl h'))
  have h3 : c (x + u + v) = c (x + h + u + v) := by
    by_contra h'; exact hcon (Or.inr (Or.inr h'))
  -- the common value of the triple is not `c x`, hence it is `c (x + h)`
  have hne : c (x + u) ≠ c x := fun h0 =>
    hx ⟨h0, by rw [← htriple.1, h0], by rw [← htriple.2, ← htriple.1, h0]⟩
  have heq : c (x + u) = c (x + h) := by
    revert hne hxh
    cases c (x + u) <;> cases c x <;> cases c (x + h) <;> simp
  exact hxh' ⟨by rw [← h1, heq], by rw [← h2, ← htriple.1, heq],
    by rw [← h3, ← htriple.2, ← htriple.1, heq]⟩

/-- A colour as an element of `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by
  intro a b; cases a <;> cases b <;> simp [bit]

/-- Four colours with even parity which are not all equal are split two-to-two. -/
theorem balanced_of_bit_sum_eq_zero {b0 b1 b2 b3 : Bool}
    (h : bit b0 + bit b1 + bit b2 + bit b3 = 0) (hne : ¬(b1 = b0 ∧ b2 = b0 ∧ b3 = b0)) :
    spin b0 + spin b1 + spin b2 + spin b3 = 0 := by
  revert h hne
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [bit, spin] <;> decide

/-- **Theorem 12, Step 5** (deterministic part).  Suppose the mod-2 vertex sum of twelve unit
squares `(x g; u g, v g)` is the pair `{p, p + d}` (as in `lemma11`).  If a colouring `ω`
gives different colours to `p` and `p + d` and none of the twelve squares is monochromatic,
then one of them is split two-to-two: its four spins sum to zero. -/
theorem exists_balanced_square (ω : E3 → Bool) {p d : E3} {x u v : Fin 3 × Bool × Bool → E3}
    (hpar : ∀ col : E3 → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d))
    (hne : ω p ≠ ω (p + d)) (hav : ∀ g, ¬Mono ω (x g) (u g) (v g)) :
    ∃ g, spin (ω (x g)) + spin (ω (x g + u g)) + spin (ω (x g + v g)) +
      spin (ω (x g + u g + v g)) = 0 := by
  obtain ⟨g, hg⟩ := exists_even_square (fun y => bit (ω y)) (hpar _)
    (fun h => hne (bit_injective h))
  exact ⟨g, balanced_of_bit_sum_eq_zero hg (hav g)⟩

end UnitSquare
