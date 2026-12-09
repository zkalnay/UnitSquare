module

public import UnitSquare.AlgToReal
public import UnitSquare.Specialize

/-!
# Algebraic realizations of finite configurations

`algebraicRealization_proof : AlgebraicRealization`: a finite set of points of `ℝ³` can be moved
by less than `ε` to points with real algebraic coordinates so that all its unit squares stay
unit squares.

The paper obtains this from the transfer principle for real closed fields.  Here it follows
from `exists_algebraic_approx` (`Specialize.lean`), applied to the tuple of all coordinates of
all points of the set: the unit-square equations of Lemma 5 are polynomial relations with
rational coefficients between these coordinates.
-/

@[expose] public section

open scoped InnerProductSpace

namespace UnitSquare

theorem norm_sq_E3 (w : E3) : ‖w‖ ^ 2 = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]

/-- **Algebraic realizations.**  The instance of the transfer principle for real closed
fields used in Lemma 6 and in Step 1 of Proposition 10. -/
theorem algebraicRealization_proof : AlgebraicRealization := by
  classical
  intro J ε hε
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty ((↥J × Fin 3) ≃ Fin N) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  -- the tuple of all coordinates of all points of `J`
  obtain ⟨x, hx⟩ : ∃ x : Fin N → ℝ, ∀ (p : ↥J) (i : Fin 3), x (e (p, i)) = (p : E3) i :=
    ⟨fun k => ((e.symm k).1 : E3) (e.symm k).2, fun p i => by simp⟩
  obtain ⟨x', hx'alg, hx'ε, hrel⟩ := exists_algebraic_approx N x (ε / 2) (half_pos hε)
  -- the realization
  obtain ⟨φ, hφ⟩ : ∃ φ : E3 → E3, ∀ (p : E3) (hp : p ∈ J) (i : Fin 3),
      φ p i = x' (e (⟨p, hp⟩, i)) :=
    ⟨fun p => if hp : p ∈ J then WithLp.toLp 2 (fun i : Fin 3 => x' (e (⟨p, hp⟩, i))) else p,
      fun p hp i => by simp [hp]⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro p hp i
    rw [hφ p hp i]
    exact hx'alg _
  · intro p hp
    have hi : ∀ i : Fin 3, (φ p - p) i ^ 2 < (ε / 2) ^ 2 := by
      intro i
      have h := hx'ε (e (⟨p, hp⟩, i))
      rw [hx ⟨p, hp⟩ i, ← hφ p hp i] at h
      exact sq_lt_sq' (abs_lt.mp h).1 (abs_lt.mp h).2
    have hsq : ‖φ p - p‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_E3]
      nlinarith [hi 0, hi 1, hi 2, sq_nonneg ε]
    exact (abs_lt_of_sq_lt_sq' hsq hε.le).2
  · intro p u v hp hpu hpv hpuv hu hv huv
    -- the coordinates as polynomial variables
    obtain ⟨V, hV, hV'⟩ : ∃ V : ∀ q : E3, q ∈ J → Fin 3 → MvPolynomial (Fin N) ℚ,
        (∀ q hq i, evq x (V q hq i) = q i) ∧ (∀ q hq i, evq x' (V q hq i) = φ q i) :=
      ⟨fun q hq i => MvPolynomial.X (e (⟨q, hq⟩, i)),
        fun q hq i => by rw [evq_X, hx ⟨q, hq⟩ i], fun q hq i => by rw [evq_X, hφ q hq i]⟩
    have hu' : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      rw [← norm_sq_E3, hu]
      norm_num
    have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      rw [← norm_sq_E3, hv]
      norm_num
    have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
      rw [← inner_E3]
      exact huv
    have cu : ∀ i, (p + u) i = p i + u i := fun i => rfl
    have cv : ∀ i, (p + v) i = p i + v i := fun i => rfl
    have cuv : ∀ i, (p + u + v) i = p i + u i + v i := fun i => rfl
    -- the unit-square equations are rational relations between the coordinates
    have r1 := hrel
      ((V _ hpu 0 - V _ hp 0) * (V _ hpu 0 - V _ hp 0) +
        (V _ hpu 1 - V _ hp 1) * (V _ hpu 1 - V _ hp 1) +
        (V _ hpu 2 - V _ hp 2) * (V _ hpu 2 - V _ hp 2) - 1)
      (by
        simp only [map_sub, map_add, map_mul, map_one, hV, cu, add_sub_cancel_left]
        linarith)
    have r2 := hrel
      ((V _ hpv 0 - V _ hp 0) * (V _ hpv 0 - V _ hp 0) +
        (V _ hpv 1 - V _ hp 1) * (V _ hpv 1 - V _ hp 1) +
        (V _ hpv 2 - V _ hp 2) * (V _ hpv 2 - V _ hp 2) - 1)
      (by
        simp only [map_sub, map_add, map_mul, map_one, hV, cv, add_sub_cancel_left]
        linarith)
    have r3 := hrel
      ((V _ hpu 0 - V _ hp 0) * (V _ hpv 0 - V _ hp 0) +
        (V _ hpu 1 - V _ hp 1) * (V _ hpv 1 - V _ hp 1) +
        (V _ hpu 2 - V _ hp 2) * (V _ hpv 2 - V _ hp 2))
      (by
        simp only [map_sub, map_add, map_mul, hV, cu, cv, add_sub_cancel_left]
        linarith)
    have r4 : ∀ i, φ (p + u + v) i = φ p i + (φ (p + u) i - φ p i) + (φ (p + v) i - φ p i) := by
      intro i
      have h := hrel (V _ hpuv i - V _ hpu i - V _ hpv i + V _ hp i)
        (by
          simp only [map_sub, map_add, hV, cu, cv, cuv]
          ring)
      simp only [map_sub, map_add, hV'] at h
      linarith
    simp only [map_sub, map_add, map_mul, map_one, hV'] at r1 r2 r3
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : ‖φ (p + u) - φ p‖ ^ 2 = 1 := by
        rw [norm_sq_E3]
        show (φ (p + u) 0 - φ p 0) * (φ (p + u) 0 - φ p 0) +
          (φ (p + u) 1 - φ p 1) * (φ (p + u) 1 - φ p 1) +
          (φ (p + u) 2 - φ p 2) * (φ (p + u) 2 - φ p 2) = 1
        linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · have h : ‖φ (p + v) - φ p‖ ^ 2 = 1 := by
        rw [norm_sq_E3]
        show (φ (p + v) 0 - φ p 0) * (φ (p + v) 0 - φ p 0) +
          (φ (p + v) 1 - φ p 1) * (φ (p + v) 1 - φ p 1) +
          (φ (p + v) 2 - φ p 2) * (φ (p + v) 2 - φ p 2) = 1
        linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · rw [inner_E3]
      show (φ (p + u) 0 - φ p 0) * (φ (p + v) 0 - φ p 0) +
        (φ (p + u) 1 - φ p 1) * (φ (p + v) 1 - φ p 1) +
        (φ (p + u) 2 - φ p 2) * (φ (p + v) 2 - φ p 2) = 0
      linarith
    · ext i
      exact r4 i

end UnitSquare
