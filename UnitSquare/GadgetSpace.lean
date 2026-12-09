module

public import UnitSquare.Defs
public import UnitSquare.Gadget

/-!
# Lemma 11: twelve nearby unit squares

`UnitSquare.exists_gadget` is Lemma 11 of the paper for a unit square `(p; A, B)` in a real
inner product space with a unit normal `n`; `UnitSquare.lemma11` is the statement in `ℝ³`.

Given a countable set `E` of forbidden displacements and `δ > 0`, there are a displacement
`d ≠ 0` with `‖d‖ < δ`, `d ∉ E`, and twelve unit squares `(x g; u g, v g)` such that

* their corners are within `δ` of the respective corners of the reference square
  (`‖x g - p‖, ‖u g - A‖, ‖v g - B‖ < δ`);
* each of them is *generic*: none of its pair displacements `u g, v g, u g ± v g` lies in `E`;
* their symmetric difference is the pair `{p, p + d}`: for every colouring
  `col : V → ZMod 2`, the twelve parities sum to `col p + col (p + d)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace UnitSquare

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `(A, B, n)` is an orthonormal triple. -/
structure IsFrame (A B n : V) : Prop where
  normA : ‖A‖ = 1
  normB : ‖B‖ = 1
  normN : ‖n‖ = 1
  AB : ⟪A, B⟫_ℝ = 0
  An : ⟪A, n⟫_ℝ = 0
  Bn : ⟪B, n⟫_ℝ = 0

/-- The vector with coordinates `w` in the frame `(A, B, n)`. -/
def fromCoord (A B n : V) (w : Coord) : V := w 0 • A + w 1 • B + w 2 • n

variable {A B n : V}

theorem fromCoord_add (v w : Coord) :
    fromCoord A B n (v + w) = fromCoord A B n v + fromCoord A B n w := by
  simp only [fromCoord, Pi.add_apply, add_smul]; abel

theorem fromCoord_sub (v w : Coord) :
    fromCoord A B n (v - w) = fromCoord A B n v - fromCoord A B n w := by
  simp only [fromCoord, Pi.sub_apply, sub_smul]; abel

@[simp] theorem fromCoord_zero : fromCoord A B n 0 = 0 := by simp [fromCoord]

theorem fromCoord_single_zero : fromCoord A B n (Pi.single 0 1) = A := by simp [fromCoord]

theorem fromCoord_single_one : fromCoord A B n (Pi.single 1 1) = B := by simp [fromCoord]

theorem inner_fromCoord (hf : IsFrame A B n) (v w : Coord) :
    ⟪fromCoord A B n v, fromCoord A B n w⟫_ℝ = dot v w := by
  have hAA : ⟪A, A⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf.normA]; norm_num
  have hBB : ⟪B, B⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf.normB]; norm_num
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf.normN]; norm_num
  have hBA : ⟪B, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact hf.AB
  have hnA : ⟪n, A⟫_ℝ = 0 := by rw [real_inner_comm]; exact hf.An
  have hnB : ⟪n, B⟫_ℝ = 0 := by rw [real_inner_comm]; exact hf.Bn
  simp only [fromCoord, dot, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hAA, hBB, hnn, hBA, hnA, hnB, hf.AB, hf.An, hf.Bn]
  ring

theorem norm_fromCoord_sq (hf : IsFrame A B n) (w : Coord) :
    ‖fromCoord A B n w‖ ^ 2 = dot w w := by
  rw [← real_inner_self_eq_norm_sq, inner_fromCoord hf]

theorem norm_fromCoord_lt (hf : IsFrame A B n) {w : Coord} {δ : ℝ} (hδ : 0 < δ)
    (h : dot w w < δ ^ 2) : ‖fromCoord A B n w‖ < δ := by
  rw [← norm_fromCoord_sq hf] at h
  have := abs_lt_of_sq_lt_sq h hδ.le
  rwa [abs_norm] at this

theorem eq_one_of_sq_eq_one {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = 1) : r = 1 := by
  have h1 : (r - 1) * (r + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith

theorem norm_fromCoord_eq_one (hf : IsFrame A B n) {w : Coord} (h : dot w w = 1) :
    ‖fromCoord A B n w‖ = 1 := by
  rw [← norm_fromCoord_sq hf] at h
  exact eq_one_of_sq_eq_one (norm_nonneg _) h

theorem fromCoord_injective (hf : IsFrame A B n) : Function.Injective (fromCoord A B n) := by
  intro v w h
  have h1 : fromCoord A B n (v - w) = 0 := by rw [fromCoord_sub, h, sub_self]
  have h2 : dot (v - w) (v - w) = 0 := by rw [← norm_fromCoord_sq hf, h1]; simp
  exact sub_eq_zero.mp (dot_self_eq_zero h2)

/-- **Lemma 11** in a real inner product space, for the unit square `(p; A, B)` with unit
normal `n`. -/
theorem exists_gadget (hf : IsFrame A B n) (p : V) {E : Set V} (hE : E.Countable) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (d : V) (x u v : Fin 3 × Bool × Bool → V),
      d ≠ 0 ∧ ‖d‖ < δ ∧ d ∉ E ∧
      (∀ g, ‖u g‖ = 1 ∧ ‖v g‖ = 1 ∧ ⟪u g, v g⟫_ℝ = 0) ∧
      (∀ g, ‖x g - p‖ < δ ∧ ‖u g - A‖ < δ ∧ ‖v g - B‖ < δ) ∧
      (∀ g, u g ∉ E ∧ v g ∉ E ∧ u g + v g ∉ E ∧ u g - v g ∉ E) ∧
      ∀ col : V → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d) := by
  have hinj := fromCoord_injective hf
  have hE' : (fromCoord A B n ⁻¹' E).Countable := hE.preimage_of_injOn hinj.injOn
  obtain ⟨d, x, u, v, hd0, hdδ, hdE, hunit, hclose, hgen, hpar⟩ := coord_gadget hE' hδ
  refine ⟨fromCoord A B n d, fun g => p + fromCoord A B n (x g), fun g => fromCoord A B n (u g),
    fun g => fromCoord A B n (v g), ?_, norm_fromCoord_lt hf hδ hdδ, hdE, ?_, ?_, ?_, ?_⟩
  · intro h; exact hd0 (hinj (h.trans fromCoord_zero.symm))
  · intro g
    obtain ⟨h1, h2, h3⟩ := hunit g
    exact ⟨norm_fromCoord_eq_one hf h1, norm_fromCoord_eq_one hf h2, by
      rw [inner_fromCoord hf]; exact h3⟩
  · intro g
    obtain ⟨h1, h2, h3⟩ := hclose g
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel_left]; exact norm_fromCoord_lt hf hδ h1
    · have e : fromCoord A B n (u g) - A = fromCoord A B n (u g - Pi.single 0 1) := by
        rw [fromCoord_sub, fromCoord_single_zero]
      show ‖fromCoord A B n (u g) - A‖ < δ
      rw [e]; exact norm_fromCoord_lt hf hδ h2
    · have e : fromCoord A B n (v g) - B = fromCoord A B n (v g - Pi.single 1 1) := by
        rw [fromCoord_sub, fromCoord_single_one]
      show ‖fromCoord A B n (v g) - B‖ < δ
      rw [e]; exact norm_fromCoord_lt hf hδ h3
  · intro g
    obtain ⟨h1, h2, h3, h4⟩ := hgen g
    exact ⟨h1, h2, by rw [← fromCoord_add]; exact h3, by rw [← fromCoord_sub]; exact h4⟩
  · intro col
    have h := hpar (fun w => col (p + fromCoord A B n w))
    simp only [par_comp_affine col p (fromCoord A B n) fromCoord_add] at h
    rw [h, fromCoord_zero, add_zero]

end Frame

/-! ### Euclidean three-space -/

theorem inner_E3 (x y : E3) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- An orthonormal pair in `ℝ³` has a unit normal (the cross product). -/
theorem exists_normal {A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : ⟪A, B⟫_ℝ = 0) :
    ∃ n : E3, IsFrame A B n := by
  have hAA : A 0 * A 0 + A 1 * A 1 + A 2 * A 2 = 1 := by
    rw [← inner_E3, real_inner_self_eq_norm_sq, hA]; norm_num
  have hBB : B 0 * B 0 + B 1 * B 1 + B 2 * B 2 = 1 := by
    rw [← inner_E3, real_inner_self_eq_norm_sq, hB]; norm_num
  have hAB' : A 0 * B 0 + A 1 * B 1 + A 2 * B 2 = 0 := by rw [← inner_E3]; exact hAB
  refine ⟨!₂[A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0],
    hA, hB, ?_, hAB, ?_, ?_⟩
  · have h : ‖(!₂[A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0] : E3)‖ ^ 2
        = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_E3]
      simp
      linear_combination (B 0 * B 0 + B 1 * B 1 + B 2 * B 2) * hAA + hBB -
        (A 0 * B 0 + A 1 * B 1 + A 2 * B 2) * hAB'
    exact eq_one_of_sq_eq_one (norm_nonneg _) h
  · rw [inner_E3]; simp; ring
  · rw [inner_E3]; simp; ring

/-- **Lemma 11.**  Let `(p; A, B)` be a unit square in `ℝ³`, `E` a countable set of
displacements and `δ > 0`.  There are a displacement `d ≠ 0`, `‖d‖ < δ`, `d ∉ E`, and twelve
unit squares `(x g; u g, v g)`, `g : Fin 3 × Bool × Bool`, whose corners are within `δ` of
the respective corners of the given square, none of whose pair displacements
`u g, v g, u g ± v g` belongs to `E`, and whose symmetric difference is the pair
`{p, p + d}`. -/
theorem lemma11 {A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : ⟪A, B⟫_ℝ = 0) (p : E3)
    {E : Set E3} (hE : E.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : E3) (x u v : Fin 3 × Bool × Bool → E3),
      d ≠ 0 ∧ ‖d‖ < δ ∧ d ∉ E ∧
      (∀ g, ‖u g‖ = 1 ∧ ‖v g‖ = 1 ∧ ⟪u g, v g⟫_ℝ = 0) ∧
      (∀ g, ‖x g - p‖ < δ ∧ ‖u g - A‖ < δ ∧ ‖v g - B‖ < δ) ∧
      (∀ g, u g ∉ E ∧ v g ∉ E ∧ u g + v g ∉ E ∧ u g - v g ∉ E) ∧
      ∀ col : E3 → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d) := by
  obtain ⟨n, hf⟩ := exists_normal hA hB hAB
  exact exists_gadget hf p hE hδ

/-- The gadget has twelve squares, an even number. -/
theorem card_gadget_index : Fintype.card (Fin 3 × Bool × Bool) = 12 := by
  simp [Fintype.card_prod]

/-- **Theorem 12, Step 5** (deterministic part).  In the gadget of Lemma 11, if the two
endpoints `p` and `p + d` have different colours, then at least one of the twelve squares
carries an even number of each colour. -/
theorem exists_even_square {V : Type*} [AddCommGroup V] (col : V → ZMod 2) {p d : V}
    {x u v : Fin 3 × Bool × Bool → V}
    (hpar : ∑ g, par col (x g) (u g) (v g) = col p + col (p + d)) (hne : col p ≠ col (p + d)) :
    ∃ g, par col (x g) (u g) (v g) = 0 :=
  exists_par_eq_zero (by rw [card_gadget_index]; decide) _ hpar hne

end UnitSquare
