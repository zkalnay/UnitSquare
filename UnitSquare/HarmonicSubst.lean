module

public import UnitSquare.HarmonicPoly

/-!
# Harmonic polynomials: orthogonal substitutions and the Fischer decomposition

* `lap_subst`: the Laplacian commutes with the linear substitution given by a matrix with
  orthonormal rows, so harmonic homogeneous polynomials are invariant under `O(3)`.
* `circ_harmonic_frame`: the zonal mean value property about an arbitrary axis.
* `mem_span_harmSet`: every polynomial is a linear combination of polynomials `r^{2k} Y` with
  `Y` homogeneous harmonic (Fischer decomposition).  On the unit sphere `r² = 1`, so the
  restrictions of harmonic homogeneous polynomials span the restrictions of all polynomials.
-/

@[expose] public section

open MvPolynomial
open scoped Real

namespace UnitSquare

/-! ### Linear substitutions -/

/-- The linear form `u_i x₀ + v_i x₁ + w_i x₂`. -/
noncomputable def linForm (u v w : Fin 3 → ℝ) (i : Fin 3) : Poly :=
  C (u i) * X 0 + C (v i) * X 1 + C (w i) * X 2

/-- The linear substitution `Q ↦ Q(x₀ u + x₁ v + x₂ w)`. -/
noncomputable def subst (u v w : Fin 3 → ℝ) : Poly →ₐ[ℝ] Poly := aeval (linForm u v w)

variable {u v w : Fin 3 → ℝ}

theorem subst_X (u v w : Fin 3 → ℝ) (k : Fin 3) : subst u v w (X k) = linForm u v w k :=
  aeval_X _ _

theorem subst_C (u v w : Fin 3 → ℝ) (a : ℝ) : subst u v w (C a) = C a := by
  rw [subst, aeval_C, algebraMap_eq]

theorem eval_linForm (u v w x : Fin 3 → ℝ) (i : Fin 3) :
    eval x (linForm u v w i) = u i * x 0 + v i * x 1 + w i * x 2 := by
  simp [linForm]

theorem eval_subst (u v w x : Fin 3 → ℝ) (Q : Poly) :
    eval x (subst u v w Q) = eval (fun i => u i * x 0 + v i * x 1 + w i * x 2) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [subst_C, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp, subst_X, eval_linForm, eval_X]

theorem isHomogeneous_linForm (u v w : Fin 3 → ℝ) (i : Fin 3) :
    (linForm u v w i).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

theorem isHomogeneous_subst {Q : Poly} {m : ℕ} (hQ : Q.IsHomogeneous m) :
    (subst u v w Q).IsHomogeneous m := by
  have h := hQ.aeval (linForm u v w) (isHomogeneous_linForm u v w)
  rwa [one_mul] at h

theorem pderiv_linForm (u v w : Fin 3 → ℝ) (i : Fin 3) :
    pderiv 0 (linForm u v w i) = C (u i) ∧ pderiv 1 (linForm u v w i) = C (v i) ∧
      pderiv 2 (linForm u v w i) = C (w i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [linForm, pderiv_X]

/-- The chain rule for a linear substitution. -/
theorem pderiv_subst (u v w : Fin 3 → ℝ) (j : Fin 3) (Q : Poly) :
    pderiv j (subst u v w Q) =
      pderiv j (linForm u v w 0) * subst u v w (pderiv 0 Q) +
        pderiv j (linForm u v w 1) * subst u v w (pderiv 1 Q) +
        pderiv j (linForm u v w 2) * subst u v w (pderiv 2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p k hp =>
    simp only [map_mul, subst_X, pderiv_mul, hp, map_add]
    fin_cases k <;> simp [pderiv_X] <;> ring

/-- The Laplacian commutes with a linear substitution whose matrix has orthonormal rows. -/
theorem lap_subst
    (hrow : ∀ i k : Fin 3, u i * u k + v i * v k + w i * w k = if i = k then 1 else 0)
    (Q : Poly) : lap (subst u v w Q) = subst u v w (lap Q) := by
  have d0 : ∀ F : Poly, pderiv 0 (subst u v w F) = C (u 0) * subst u v w (pderiv 0 F) +
      C (u 1) * subst u v w (pderiv 1 F) + C (u 2) * subst u v w (pderiv 2 F) := fun F => by
    rw [pderiv_subst, (pderiv_linForm u v w 0).1, (pderiv_linForm u v w 1).1,
      (pderiv_linForm u v w 2).1]
  have d1 : ∀ F : Poly, pderiv 1 (subst u v w F) = C (v 0) * subst u v w (pderiv 0 F) +
      C (v 1) * subst u v w (pderiv 1 F) + C (v 2) * subst u v w (pderiv 2 F) := fun F => by
    rw [pderiv_subst, (pderiv_linForm u v w 0).2.1, (pderiv_linForm u v w 1).2.1,
      (pderiv_linForm u v w 2).2.1]
  have d2 : ∀ F : Poly, pderiv 2 (subst u v w F) = C (w 0) * subst u v w (pderiv 0 F) +
      C (w 1) * subst u v w (pderiv 1 F) + C (w 2) * subst u v w (pderiv 2 F) := fun F => by
    rw [pderiv_subst, (pderiv_linForm u v w 0).2.2, (pderiv_linForm u v w 1).2.2,
      (pderiv_linForm u v w 2).2.2]
  have R : ∀ i k : Fin 3, (C (u i) * C (u k) + C (v i) * C (v k) + C (w i) * C (w k) : Poly) =
      C (if i = k then 1 else 0) := by
    intro i k
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hrow i k]
  have R00 := R 0 0
  have R11 := R 1 1
  have R22 := R 2 2
  have R01 := R 0 1
  have R02 := R 0 2
  have R12 := R 1 2
  rw [ite_eq_left rfl, map_one] at R00 R11 R22
  rw [ite_eq_right (by decide), map_zero] at R01 R02 R12
  simp only [lap_apply, map_add, d0, d1, d2, pderiv_C_mul]
  rw [pderiv_comm 1 0 Q, pderiv_comm 2 0 Q, pderiv_comm 2 1 Q]
  linear_combination subst u v w (pderiv 0 (pderiv 0 Q)) * R00 +
    subst u v w (pderiv 1 (pderiv 1 Q)) * R11 + subst u v w (pderiv 2 (pderiv 2 Q)) * R22 +
    2 * subst u v w (pderiv 0 (pderiv 1 Q)) * R01 +
    2 * subst u v w (pderiv 0 (pderiv 2 Q)) * R02 +
    2 * subst u v w (pderiv 1 (pderiv 2 Q)) * R12

/-- **The zonal mean value property about an arbitrary axis.**  If the matrix with columns
`u, v, w` is orthogonal and `Q` is homogeneous harmonic of degree `m`, then the mean of `Q`
over the circle `{z u + s cos θ v + s sin θ w}` is `Q(u) P_m(z)`. -/
theorem circ_harmonic_frame
    (hrow : ∀ i k : Fin 3, u i * u k + v i * v k + w i * w k = if i = k then 1 else 0)
    {z s : ℝ} (hzs : z ^ 2 + s ^ 2 = 1) {m : ℕ} {Q : Poly} (hQ : Q.IsHomogeneous m)
    (hL : lap Q = 0) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        eval (fun i => u i * z + v i * (s * Real.cos θ) + w i * (s * Real.sin θ)) Q =
      eval u Q * legendre z m := by
  have h := circ_harmonic hzs m (subst u v w Q) (isHomogeneous_subst hQ)
    (by rw [lap_subst hrow, hL, map_zero])
  rw [circ_apply] at h
  simp only [eval_subst] at h
  have hp : (fun i => u i * (![1, 0, 0] : Fin 3 → ℝ) 0 + v i * (![1, 0, 0] : Fin 3 → ℝ) 1 +
      w i * (![1, 0, 0] : Fin 3 → ℝ) 2) = u := by
    funext i; simp
  rw [hp] at h
  exact h

/-! ### The Fischer decomposition -/

/-- The squared radius `x₀² + x₁² + x₂²`. -/
noncomputable def rsq : Poly := X 0 * X 0 + X 1 * X 1 + X 2 * X 2

theorem eval_rsq (x : Fin 3 → ℝ) : eval x rsq = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
  simp [rsq]

theorem isHomogeneous_rsq : rsq.IsHomogeneous 2 :=
  (((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 0)).add
    ((isHomogeneous_X ℝ 1).mul (isHomogeneous_X ℝ 1))).add
    ((isHomogeneous_X ℝ 2).mul (isHomogeneous_X ℝ 2))

theorem lap_rsq_mul (F : Poly) : lap (rsq * F) =
    rsq * lap F + 4 * (X 0 * pderiv 0 F + X 1 * pderiv 1 F + X 2 * pderiv 2 F) + 6 * F := by
  simp only [lap_apply, rsq, pderiv_mul, map_add, pderiv_X, Pi.single_apply]
  simp
  ring

theorem lap_rsq_mul_of_isHomogeneous {F : Poly} {n : ℕ} (hF : F.IsHomogeneous n) :
    lap (rsq * F) = rsq * lap F + C (4 * (n : ℝ) + 6) * F := by
  have hC : (C (4 * (n : ℝ) + 6) : Poly) = 4 * C (n : ℝ) + 6 := by
    rw [map_add, map_mul]
    congr 1
  rw [lap_rsq_mul, euler hF, hC]
  ring

theorem lap_rsq_pow_mul {Y : Poly} {j : ℕ} (hY : Y.IsHomogeneous j) (hL : lap Y = 0) (k : ℕ) :
    lap (rsq ^ (k + 1) * Y) =
      C ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 2 * (j : ℝ) + 3)) * (rsq ^ k * Y) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul, lap_rsq_mul_of_isHomogeneous hY, hL, mul_zero,
      zero_add]
    congr 2
    push_cast
    ring
  | succ k ih =>
    have hh : (rsq ^ (k + 1) * Y).IsHomogeneous (2 * (k + 1) + j) :=
      (isHomogeneous_rsq.pow (k + 1)).mul hY
    have e : rsq * (rsq ^ k * Y) = rsq ^ (k + 1) * Y := by rw [pow_succ']; ring
    rw [pow_succ' rsq (k + 1), mul_assoc, lap_rsq_mul_of_isHomogeneous hh, ih, mul_left_comm, e,
      ← add_mul, ← map_add]
    congr 2
    push_cast
    ring

/-- Polynomials `r^{2k} Y` of degree `n`, with `Y` homogeneous harmonic. -/
def fischerSet (n : ℕ) : Set Poly :=
  {F | ∃ k j : ℕ, ∃ Y : Poly, 2 * k + j = n ∧ Y.IsHomogeneous j ∧ lap Y = 0 ∧ F = rsq ^ k * Y}

theorem span_fischerSet_le (n : ℕ) :
    Submodule.span ℝ (fischerSet n) ≤ homogeneousSubmodule (Fin 3) ℝ n := by
  refine Submodule.span_le.mpr ?_
  rintro F ⟨k, j, Y, hkj, hY, -, rfl⟩
  have h := (isHomogeneous_rsq.pow k).mul hY
  rw [hkj] at h
  exact h

/-- The Laplacian maps the span of `fischerSet (n + 2)` onto the span of `fischerSet n`. -/
theorem exists_lap_eq {n : ℕ} {F : Poly} (hF : F ∈ Submodule.span ℝ (fischerSet n)) :
    ∃ G ∈ Submodule.span ℝ (fischerSet (n + 2)), lap G = F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k, j, Y, hkj, hY, hL, rfl⟩ := hF
    have hc : (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 2 * (j : ℝ) + 3) ≠ 0 := by positivity
    refine ⟨((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 2 * (j : ℝ) + 3))⁻¹ • (rsq ^ (k + 1) * Y),
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 1, j, Y, by omega, hY, hL, rfl⟩), ?_⟩
    rw [map_smul, lap_rsq_pow_mul hY hL, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add F₁ F₂ _ _ h₁ h₂ =>
    obtain ⟨G₁, hG₁, e₁⟩ := h₁
    obtain ⟨G₂, hG₂, e₂⟩ := h₂
    exact ⟨G₁ + G₂, Submodule.add_mem _ hG₁ hG₂, by rw [map_add, e₁, e₂]⟩
  | smul c F _ h =>
    obtain ⟨G, hG, e⟩ := h
    exact ⟨c • G, Submodule.smul_mem _ _ hG, by rw [map_smul, e]⟩

theorem pderiv_eq_zero_of_isHomogeneous_zero {F : Poly} (h : F.IsHomogeneous 0) (i : Fin 3) :
    pderiv i F = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

theorem isHomogeneous_lap {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) :
    (lap P).IsHomogeneous (n - 1 - 1) := by
  rw [lap_apply]
  exact (hP.pderiv.pderiv.add hP.pderiv.pderiv).add hP.pderiv.pderiv

/-- **Fischer decomposition.**  A homogeneous polynomial of degree `n` is a sum of polynomials
`r^{2k} Y` with `Y` harmonic homogeneous of degree `n - 2k`. -/
theorem fischer (n : ℕ) : ∀ P : Poly, P.IsHomogeneous n → P ∈ Submodule.span ℝ (fischerSet n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP
    have hlow : ∀ P : Poly, P.IsHomogeneous n → n - 1 = 0 → P ∈ Submodule.span ℝ (fischerSet n) := by
      intro P hP hn
      have hd : ∀ i : Fin 3, pderiv i (pderiv i P) = 0 := fun i =>
        pderiv_eq_zero_of_isHomogeneous_zero (hn ▸ hP.pderiv) i
      have hL : lap P = 0 := by rw [lap_apply, hd, hd, hd]; simp
      exact Submodule.subset_span ⟨0, n, P, by omega, hP, hL, by rw [pow_zero, one_mul]⟩
    rcases n with _ | _ | n
    · exact hlow P hP rfl
    · exact hlow P hP rfl
    · have hl : (lap P).IsHomogeneous n := isHomogeneous_lap hP
      obtain ⟨G, hG, hGl⟩ := exists_lap_eq (ih n (by omega) _ hl)
      have hGh : G.IsHomogeneous (n + 2) := span_fischerSet_le _ hG
      have hsub : P - G ∈ Submodule.span ℝ (fischerSet (n + 2)) :=
        Submodule.subset_span ⟨0, n + 2, P - G, by omega, hP.sub hGh,
          by rw [map_sub, hGl, sub_self], by rw [pow_zero, one_mul]⟩
      have := Submodule.add_mem _ hsub hG
      rwa [sub_add_cancel] at this

/-- Polynomials `r^{2k} Y`, with `Y` homogeneous harmonic. -/
def harmSet : Set Poly :=
  {F | ∃ k j : ℕ, ∃ Y : Poly, Y.IsHomogeneous j ∧ lap Y = 0 ∧ F = rsq ^ k * Y}

/-- Every polynomial is a linear combination of polynomials `r^{2k} Y` with `Y` homogeneous
harmonic. -/
theorem mem_span_harmSet (P : Poly) : P ∈ Submodule.span ℝ harmSet := by
  have hsub : ∀ n, fischerSet n ⊆ harmSet := by
    rintro n F ⟨k, j, Y, -, hY, hL, rfl⟩
    exact ⟨k, j, Y, hY, hL, rfl⟩
  rw [← sum_homogeneousComponent P]
  refine Submodule.sum_mem _ fun n _ => ?_
  exact Submodule.span_mono (hsub n) (fischer n _ (homogeneousComponent_isHomogeneous n P))

end UnitSquare
