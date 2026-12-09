module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Parity identities behind Lemma 11

In the paper, Lemma 11 is proved in the group algebra `𝔽₂[ℝ³]` of translations: with
`D_a = 1 + T_a`, the product `D_a D_b` is the vertex set `{0, a, b, a + b}` of a parallelogram
and sums are symmetric differences.  Evaluating such an identity on a colouring
`c : V → ZMod 2` turns a symmetric difference into a sum of colours, so we state the identities
directly for the *parity*
`par c x a b = c x + c (x + a) + c (x + b) + c (x + a + b)`.

* `par_split`  is `D_h D_a = D_a D_b + T_h D_a D_{b'}` for `b = h + b'` (Figure 8);
* `par_four`   expresses a parallelogram with sides `h, k` through four parallelograms (Step 1);
* `par_three`  is the three-rectangle identity of Step 2 (Figure 9);
* `exists_par_eq_zero` is the counting argument of Step 5 in the proof of Theorem 12.

Everything here holds in an arbitrary abelian group `V`; the geometry (that the parallelograms
are unit squares) is in `UnitSquare.Gadget`.
-/

@[expose] public section

namespace UnitSquare

variable {V : Type*} [AddCommGroup V]

/-- The parity of the colouring `c` on the four vertices `x, x + a, x + b, x + a + b`. -/
def par (c : V → ZMod 2) (x a b : V) : ZMod 2 :=
  c x + c (x + a) + c (x + b) + c (x + a + b)

theorem two_eq_zero_zmod : (2 : ZMod 2) = 0 := by decide

theorem par_comm (c : V → ZMod 2) (x a b : V) : par c x a b = par c x b a := by
  unfold par
  rw [add_right_comm x b a]
  ring

/-- `D_h D_a = D_a D_b + T_h D_a D_{b'}` whenever `b = h + b'`: the parallelograms
`(x; a, b)` and `(x + h; a, b')` share the side from `x + b` to `x + a + b`, and their
symmetric difference is the parallelogram `(x; h, a)`. -/
theorem par_split (c : V → ZMod 2) (x a h b b' : V) (hb : b = h + b') :
    par c x h a = par c x a b + par c (x + h) a b' := by
  have e1 : x + h + b' = x + b := by rw [hb, add_assoc]
  have e2 : x + h + a + b' = x + a + b := by rw [hb]; abel
  simp only [par, e1, e2]
  linear_combination (-(c (x + b) + c (x + a + b))) * two_eq_zero_zmod

/-- **Lemma 11, Step 1** (parity form): a parallelogram with sides `h`, `k` is the mod-2 sum
of four parallelograms with sides `a, b`, `a, b'`, `a', b₂`, `a', b₂'`, provided
`a - a' = k` and `b - b' = b₂ - b₂' = h`. -/
theorem par_four (c : V → ZMod 2) (x h k a a' b b' b₂ b₂' : V)
    (ha : a = k + a') (hb : b = h + b') (hb₂ : b₂ = h + b₂') :
    par c x h k =
      par c x a b + par c (x + h) a b' + par c (x + k) a' b₂ + par c (x + k + h) a' b₂' := by
  rw [par_comm c x h k, par_split c x h k a a' ha, par_split c x a h b b' hb,
    par_split c (x + k) a' h b₂ b₂' hb₂]
  ring

/-- **Lemma 11, Step 2** (parity form): for the rectangle `U, W, Vv, Z = Vv + W - U` and a
point `X`, the three parallelograms `(U; W - U, Vv - U)`, `(U; X - U, Vv - X)` and
`(X; W - X, Z - X)` have mod-2 sum the pair `{U + Vv - X, W + Z - X}`. -/
theorem par_three (c : V → ZMod 2) (U Vv W X : V) :
    par c U (W - U) (Vv - U) + par c U (X - U) (Vv - X) + par c X (W - X) (Vv + W - U - X) =
      c (U + Vv - X) + c (W + (Vv + W - U) - X) := by
  have e1 : U + (W - U) = W := by abel
  have e2 : U + (Vv - U) = Vv := by abel
  have e3 : W + (Vv - U) = Vv + W - U := by abel
  have e4 : U + (X - U) = X := by abel
  have e5 : U + (Vv - X) = U + Vv - X := by abel
  have e6 : X + (Vv - X) = Vv := by abel
  have e7 : X + (W - X) = W := by abel
  have e8 : X + (Vv + W - U - X) = Vv + W - U := by abel
  have e9 : W + (Vv + W - U - X) = W + (Vv + W - U) - X := by abel
  simp only [par, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  linear_combination (c U + c W + c Vv + c (Vv + W - U) + c X) * two_eq_zero_zmod

/-- **Theorem 12, Step 5** (counting part): if an even number of parities sum to `p + q` with
`p ≠ q`, one of them is zero.  Applied to the twelve squares of the gadget: if the two
endpoint colours differ, some gadget square carries an even number of each colour. -/
theorem exists_par_eq_zero {ι : Type*} [Fintype ι] (hι : Even (Fintype.card ι))
    (f : ι → ZMod 2) {p q : ZMod 2} (h : ∑ g, f g = p + q) (hpq : p ≠ q) : ∃ g, f g = 0 := by
  by_contra hcon
  have hall : ∀ g, f g = 1 := fun g => by
    have h0 : f g ≠ 0 := fun h0 => hcon ⟨g, h0⟩
    revert h0
    generalize f g = y
    revert y
    decide
  have hsum : ∑ g, f g = (Fintype.card ι : ZMod 2) := by
    simp [hall]
  have h0 : (Fintype.card ι : ZMod 2) = 0 := by
    obtain ⟨m, hm⟩ := hι
    rw [hm, Nat.cast_add]
    exact CharTwo.add_self_eq_zero _
  rw [hsum, h0] at h
  apply hpq
  revert h
  revert p q
  decide

end UnitSquare
