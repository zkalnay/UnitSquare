module

public import UnitSquare.Certificate
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Theorem 3 in spectral form

Step 3 of the proof of Theorem 3 attaches to a pair of sign functions `f₁, f₂` on the spheres
of radii `1` and `√2` positive semidefinite real 2×2 matrices `G_l` (the Gram matrices of the
degree-`l` spherical harmonic components) with `∑ (G_l)₁₁ = ∑ (G_l)₂₂ = 1`, such that the
correlation functions are `C_ij(z) = ∑ P_l(z) (G_l)_ij` (equation (2)).

This file proves everything that happens after that expansion (Step 4): for *any* such family
`G_l`, the two square inequalities

  `C₁₁(1/2) ≤ 0`,  `2 C₂₂(3/4) + C₂₂(1/2) ≤ 0`

force `C₁₁(0) + 2 C₁₂(1/√2) ≥ 4/5917 - 1`, i.e. `q ≥ 1/5917` in equation (1).
-/

@[expose] public section

namespace UnitSquare

/-- **Theorem 3, Step 4** (the linear-programming bound), with the five relevant series given
as hypotheses.  `s` is any real with `s ^ 2 = 1/2`. -/
theorem lp_bound {s : ℝ} (hs : s ^ 2 = 1 / 2) {g11 g12 g22 : ℕ → ℝ}
    (h11 : ∀ l, 0 ≤ g11 l) (h22 : ∀ l, 0 ≤ g22 l) (h12 : ∀ l, g12 l ^ 2 ≤ g11 l * g22 l)
    (s11 : HasSum g11 1) (s22 : HasSum g22 1)
    {c11h c110 c12s c22t c22h : ℝ}
    (e11h : HasSum (fun l => legendre (1 / 2) l * g11 l) c11h)
    (e110 : HasSum (fun l => legendre 0 l * g11 l) c110)
    (e12s : HasSum (fun l => legendre s l * g12 l) c12s)
    (e22t : HasSum (fun l => legendre (3 / 4) l * g22 l) c22t)
    (e22h : HasSum (fun l => legendre (1 / 2) l * g22 l) c22h)
    (side : c11h ≤ 0) (six : 2 * c22t + c22h ≤ 0) {q : ℝ}
    (hq : c110 + 2 * c12s = 4 * q - 1) : 1 / 5917 ≤ q := by
  have key : (fun l => H11 l * g11 l + 2 * H12 s l * g12 l + H22 l * g22 l) =
      fun l => 3941 / 1000 * g11 l + 938 / 1000 * (legendre (1 / 2) l * g11 l) +
        5917 / 1000 * (legendre 0 l * g11 l) + 2 * (5917 / 1000) * (legendre s l * g12 l) +
        (1972 / 1000 * g22 l + 2 * (legendre (3 / 4) l * g22 l) +
          legendre (1 / 2) l * g22 l) := by
    funext l
    simp only [H11, H12, H22]
    ring
  -- `∑ tr (H_l G_l)` is the linear combination of correlations appearing in Step 4 …
  have hsum : HasSum (fun l => H11 l * g11 l + 2 * H12 s l * g12 l + H22 l * g22 l)
      (3941 / 1000 * 1 + 938 / 1000 * c11h + 5917 / 1000 * c110 + 2 * (5917 / 1000) * c12s +
        (1972 / 1000 * 1 + 2 * c22t + c22h)) := by
    rw [key]
    exact ((((s11.mul_left (3941 / 1000)).add (e11h.mul_left (938 / 1000))).add
      (e110.mul_left (5917 / 1000))).add (e12s.mul_left (2 * (5917 / 1000)))).add
      (((s22.mul_left (1972 / 1000)).add (e22t.mul_left 2)).add e22h)
  -- … and each trace is nonnegative by the certificate.
  have hnn := hsum.nonneg fun l => by
    obtain ⟨hA, hD, hdet⟩ := certificate hs l
    exact trace_mul_nonneg hA hD hdet (h11 l) (h22 l) (h12 l)
  linarith

/-- The spectral data attached to a pair of sign functions on the two spheres:
`g11 l, g12 l, g22 l` are the entries of the Gram matrix `G_l` of the degree-`l` spherical
harmonic components `f_{1,l}, f_{2,l}` (Step 3 of the proof of Theorem 3). -/
structure GramData where
  g11 : ℕ → ℝ
  g12 : ℕ → ℝ
  g22 : ℕ → ℝ
  nonneg11 : ∀ l, 0 ≤ g11 l
  nonneg22 : ∀ l, 0 ≤ g22 l
  /-- `G_l` is positive semidefinite. -/
  psd : ∀ l, g12 l ^ 2 ≤ g11 l * g22 l
  /-- `∑_l (G_l)₁₁ = ‖f₁‖² = 1`. -/
  hasSum11 : HasSum g11 1
  /-- `∑_l (G_l)₂₂ = ‖f₂‖² = 1`. -/
  hasSum22 : HasSum g22 1

namespace GramData

variable (G : GramData)

/-- The correlation function `C₁₁(z) = ∑_l P_l(z) (G_l)₁₁` of equation (2). -/
noncomputable def C11 (z : ℝ) : ℝ := ∑' l, legendre z l * G.g11 l

/-- The correlation function `C₁₂(z) = ∑_l P_l(z) (G_l)₁₂` of equation (2). -/
noncomputable def C12 (z : ℝ) : ℝ := ∑' l, legendre z l * G.g12 l

/-- The correlation function `C₂₂(z) = ∑_l P_l(z) (G_l)₂₂` of equation (2). -/
noncomputable def C22 (z : ℝ) : ℝ := ∑' l, legendre z l * G.g22 l

theorem abs_g12_le (l : ℕ) : |G.g12 l| ≤ (G.g11 l + G.g22 l) / 2 := by
  have h := G.psd l
  have h1 := G.nonneg11 l
  have h2 := G.nonneg22 l
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  nlinarith [sq_nonneg (G.g11 l - G.g22 l)]

theorem summable_legendre_mul {z : ℝ} (hz : |z| ≤ 1) {g m : ℕ → ℝ} (hm : Summable m)
    (hg : ∀ l, |g l| ≤ m l) : Summable fun l => legendre z l * g l := by
  refine summable_abs_iff.mp (Summable.of_nonneg_of_le (fun l => abs_nonneg _) (fun l => ?_) hm)
  rw [abs_mul]
  calc |legendre z l| * |g l| ≤ 1 * |g l| :=
        mul_le_mul_of_nonneg_right (abs_legendre_le_one hz l) (abs_nonneg _)
    _ = |g l| := one_mul _
    _ ≤ m l := hg l

/-- The series (2) converge absolutely for `|z| ≤ 1`. -/
theorem hasSum_C11 {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun l => legendre z l * G.g11 l) (G.C11 z) :=
  (summable_legendre_mul hz G.hasSum11.summable
    fun l => (abs_of_nonneg (G.nonneg11 l)).le).hasSum

theorem hasSum_C22 {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun l => legendre z l * G.g22 l) (G.C22 z) :=
  (summable_legendre_mul hz G.hasSum22.summable
    fun l => (abs_of_nonneg (G.nonneg22 l)).le).hasSum

theorem hasSum_C12 {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun l => legendre z l * G.g12 l) (G.C12 z) :=
  (summable_legendre_mul hz ((G.hasSum11.summable.add G.hasSum22.summable).div_const 2)
    G.abs_g12_le).hasSum

/-- `C₁₁(1) = ‖f₁‖² = 1`. -/
theorem C11_one : G.C11 1 = 1 := by
  have h : (fun l => legendre 1 l * G.g11 l) = G.g11 := by
    funext l; rw [legendre_at_one, one_mul]
  rw [C11, h]; exact G.hasSum11.tsum_eq

/-- **Theorem 3, spectral form.**  For any admissible spectral data, the two inequalities
coming from the nonmonochromatic inscribed unit squares,
`C₁₁(1/2) ≤ 0` and `2 C₂₂(3/4) + C₂₂(1/2) ≤ 0`, imply
`(C₁₁(0) + 2 C₁₂(1/√2) + 1) / 4 ≥ 1/5917`.
By equation (1) the left-hand side is the probability `q` that `f₁(u) = f₁(v) = f₂((u+v)/√2)`
for a Haar-random ordered orthonormal pair `(u, v)`. -/
theorem triple_bound (side : G.C11 (1 / 2) ≤ 0)
    (six : 2 * G.C22 (3 / 4) + G.C22 (1 / 2) ≤ 0) :
    1 / 5917 ≤ (G.C11 0 + 2 * G.C12 (1 / √2) + 1) / 4 := by
  have hs : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs1 : |(1 / √2 : ℝ)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hs]; norm_num
  have hh : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have ht : |(3 / 4 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  exact lp_bound hs G.nonneg11 G.nonneg22 G.psd G.hasSum11 G.hasSum22
    (G.hasSum_C11 hh) (G.hasSum_C11 h0) (G.hasSum_C12 hs1) (G.hasSum_C22 ht) (G.hasSum_C22 hh)
    side six (by ring)

end GramData

end UnitSquare
