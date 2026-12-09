module

public import UnitSquare.SpinPoly
public import UnitSquare.Steps

/-!
# Theorem 12, Steps 4–5: the parity inequality at a fixed gadget

Fix a gadget of Lemma 11: twelve unit squares `(x g; u g, v g)` whose symmetric difference is
the pair `{p, p + d}`.  Almost surely none of the twelve squares is monochromatic, so
pointwise (`gadget_pointwise`)

  `(1 - s_p s_{p+d}) / 2 ≤ ∑_g -(1/2) ∑_{i<j} s_{g,i} s_{g,j}`:

the left side is the indicator of `s_p ≠ s_{p+d}`, each term on the right is the indicator
that the square `g` is split two-to-two, and if the endpoints disagree some square is split
two-to-two (`exists_balanced_square`).

Testing this against a nonnegative polynomial `G` in the continuous parts and using the pair
identity `E[G s_x s_y] = E[G F_x F_y]` (all displacements involved lie outside the exceptional
set), we get `E[G (Y - X)] ≥ 0`, where `X`, `Y` are the same expressions with `F` in place of
`s`.  Since `Y - X` is itself a polynomial in the continuous parts, this forces `X ≤ Y` almost
surely (`ae_nonneg_of_forall_poly`, tested against the polynomials
`((2C - Z) / 2C) ^ (2n)`).  This is `gadget_test`, the conditional union bound of the paper.
-/

@[expose] public section

-- Lemmas are stated in a context with `[IsProbabilityMeasure P]` and `[IsFiniteMeasure ν]`
-- (both follow from `IsRadialLaw P ν`) even when not all are used.
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

namespace UnitSquare

variable {P : Measure (E3 → Bool)} {ν : Measure ℝ} [IsProbabilityMeasure P] [IsFiniteMeasure ν]

/-! ### Closure properties of polynomials, for functions written pointwise -/

section Closure

variable {f g : (E3 → Bool) → ℝ}

theorem polyF_const (c : ℝ) : (fun _ : E3 → Bool => c) ∈ polyF P :=
  Subalgebra.algebraMap_mem (polyF P) c

theorem polyF_add (hf : f ∈ polyF P) (hg : g ∈ polyF P) : (fun ω => f ω + g ω) ∈ polyF P :=
  add_mem hf hg

theorem polyF_sub (hf : f ∈ polyF P) (hg : g ∈ polyF P) : (fun ω => f ω - g ω) ∈ polyF P :=
  sub_mem hf hg

theorem polyF_mul (hf : f ∈ polyF P) (hg : g ∈ polyF P) : (fun ω => f ω * g ω) ∈ polyF P :=
  mul_mem hf hg

theorem polyF_const_mul (c : ℝ) (hf : f ∈ polyF P) : (fun ω => c * f ω) ∈ polyF P :=
  polyF_mul (polyF_const c) hf

theorem polyF_div_const (hf : f ∈ polyF P) (c : ℝ) : (fun ω => f ω / c) ∈ polyF P := by
  have e : (fun ω => f ω / c) = fun ω => c⁻¹ * f ω := by
    funext ω
    rw [div_eq_inv_mul]
  rw [e]
  exact polyF_const_mul _ hf

theorem polyF_pow (hf : f ∈ polyF P) (n : ℕ) : (fun ω => f ω ^ n) ∈ polyF P :=
  pow_mem hf n

theorem polyF_sum {ι : Type*} (s : Finset ι) {F : ι → (E3 → Bool) → ℝ}
    (h : ∀ i ∈ s, F i ∈ polyF P) : (fun ω => ∑ i ∈ s, F i ω) ∈ polyF P := by
  have e : (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, F i := by
    funext ω
    rw [Finset.sum_apply]
  rw [e]
  exact sum_mem h

end Closure

/-! ### Positivity from polynomial test functions -/

/-- If a polynomial `Z` in the continuous parts satisfies `E[G Z] ≥ 0` for every nonnegative
polynomial `G`, then `Z ≥ 0` almost surely. -/
theorem ae_nonneg_of_forall_poly {Z : (E3 → Bool) → ℝ} (hZ : Z ∈ polyF P)
    (hpos : ∀ G ∈ polyF P, (∀ ω, 0 ≤ G ω) → 0 ≤ ∫ ω, G ω * Z ω ∂P) : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
  have bZ := bm_of_mem_polyF hZ
  obtain ⟨C0, hC0⟩ := bZ.bdd
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ ω, |Z ω| ≤ C :=
    ⟨max C0 1, le_max_right _ _, fun ω => (hC0 ω).trans (le_max_left _ _)⟩
  have hCpos : 0 < C := by linarith
  have key : ∀ ε : ℝ, 0 < ε → P {ω | Z ω ≤ -ε} = 0 := by
    intro ε hε
    by_contra hne
    have hSm : MeasurableSet {ω | Z ω ≤ -ε} := measurableSet_le bZ.meas measurable_const
    have hp : 0 < P.real {ω | Z ω ≤ -ε} := ENNReal.toReal_pos hne (measure_ne_top P _)
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + ε / (2 * C) := ⟨_, rfl⟩
    have hq1 : 1 < q := by
      have : 0 < ε / (2 * C) := by positivity
      linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (ε * P.real {ω | Z ω ≤ -ε})) hq1
    have hBmem : (fun ω => (2 * C - Z ω) / (2 * C)) ∈ polyF P :=
      polyF_div_const (polyF_sub (polyF_const _) hZ) _
    have hGmem : (fun ω => ((2 * C - Z ω) / (2 * C)) ^ (2 * n)) ∈ polyF P := polyF_pow hBmem _
    have hG0 : ∀ ω, 0 ≤ ((2 * C - Z ω) / (2 * C)) ^ (2 * n) := fun ω => by
      rw [pow_mul]
      positivity
    have h0 := hpos _ hGmem hG0
    have hpt : ∀ ω, ((2 * C - Z ω) / (2 * C)) ^ (2 * n) * Z ω ≤
        C - (C + ε * q ^ (2 * n)) * Set.indicator {ω | Z ω ≤ -ε} (fun _ => (1 : ℝ)) ω := by
      intro ω
      have hz := abs_le.mp (hC ω)
      have hb0 : 0 ≤ (2 * C - Z ω) / (2 * C) := div_nonneg (by linarith) (by linarith)
      by_cases hω : ω ∈ {ω | Z ω ≤ -ε}
      · rw [Set.indicator_of_mem hω, mul_one]
        have hz' : Z ω ≤ -ε := hω
        have hbq : q ≤ (2 * C - Z ω) / (2 * C) := by
          rw [hq, le_div_iff₀ (by positivity)]
          field_simp
          linarith
        have hpw : q ^ (2 * n) ≤ ((2 * C - Z ω) / (2 * C)) ^ (2 * n) :=
          pow_le_pow_left₀ (by linarith) hbq _
        have hq0 : 0 ≤ q ^ (2 * n) := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hpw) (neg_nonneg.mpr (by linarith : Z ω ≤ 0)),
          mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ -ε - Z ω)]
      · rw [Set.indicator_of_notMem hω, mul_zero, sub_zero]
        by_cases hzpos : 0 ≤ Z ω
        · have hb1 : (2 * C - Z ω) / (2 * C) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          have hle1 : ((2 * C - Z ω) / (2 * C)) ^ (2 * n) ≤ 1 := pow_le_one₀ hb0 hb1
          nlinarith [hG0 ω, mul_nonneg (sub_nonneg.mpr hle1) hzpos]
        · have := mul_nonpos_of_nonneg_of_nonpos (hG0 ω) (not_le.mp hzpos).le
          linarith
    have i1 : Integrable (fun ω => ((2 * C - Z ω) / (2 * C)) ^ (2 * n) * Z ω) P :=
      ((bm_of_mem_polyF hGmem).mul bZ).integrable P
    have i3 : Integrable (fun ω => (C + ε * q ^ (2 * n)) *
        Set.indicator {ω | Z ω ≤ -ε} (fun _ => (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hSm).const_mul _
    have i2 : Integrable (fun ω => C - (C + ε * q ^ (2 * n)) *
        Set.indicator {ω | Z ω ≤ -ε} (fun _ => (1 : ℝ)) ω) P := (integrable_const C).sub i3
    have hint : ∫ ω, ((2 * C - Z ω) / (2 * C)) ^ (2 * n) * Z ω ∂P ≤
        C - (C + ε * q ^ (2 * n)) * P.real {ω | Z ω ≤ -ε} := by
      calc ∫ ω, ((2 * C - Z ω) / (2 * C)) ^ (2 * n) * Z ω ∂P
          ≤ ∫ ω, C - (C + ε * q ^ (2 * n)) *
              Set.indicator {ω | Z ω ≤ -ε} (fun _ => (1 : ℝ)) ω ∂P := integral_mono i1 i2 hpt
        _ = C - (C + ε * q ^ (2 * n)) * P.real {ω | Z ω ≤ -ε} := by
            rw [integral_sub (integrable_const C) i3, integral_const_mul,
              integral_indicator_const _ hSm]
            simp
    have hbig : C < ε * q ^ (2 * n) * P.real {ω | Z ω ≤ -ε} := by
      have h1 : C / (ε * P.real {ω | Z ω ≤ -ε}) < q ^ (2 * n) :=
        lt_of_lt_of_le hn (pow_le_pow_right₀ hq1.le (by omega))
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    nlinarith [mul_nonneg hCpos.le hp.le]
  have hnull : P {ω | Z ω < 0} = 0 := by
    have hsub : {ω | Z ω < 0} ⊆ ⋃ j : ℕ, {ω | Z ω ≤ -(1 / ((j : ℝ) + 1))} := by
      intro ω hω
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (neg_pos.mpr hω)
      exact Set.mem_iUnion.mpr ⟨j, by
        simp only [Set.mem_ofPred_eq]
        linarith⟩
    exact measure_mono_null hsub (measure_iUnion_null fun j => key _ (by positivity))
  rw [ae_iff]
  simpa using hnull

/-! ### The six pair products of a square -/

/-- The sum of the six pair products of a function at the corners of the square `(x; u, v)`. -/
def six (f : E3 → ℝ) (x u v : E3) : ℝ :=
  f x * f (x + u) + f x * f (x + v) + f x * f (x + u + v) + f (x + u) * f (x + v) +
    f (x + u) * f (x + u + v) + f (x + v) * f (x + u + v)

theorem bm_six {φ : E3 → (E3 → Bool) → ℝ} (hφ : ∀ y, BM (φ y)) (x u v : E3) :
    BM (fun ω => six (fun y => φ y ω) x u v) := by
  have b : ∀ a b, BM (fun ω => φ a ω * φ b ω) := fun a b => (hφ a).mul (hφ b)
  simp only [six]
  exact (((((b _ _).add (b _ _)).add (b _ _)).add (b _ _)).add (b _ _)).add (b _ _)

theorem toH_six {φ : E3 → (E3 → Bool) → ℝ} (hφ : ∀ y, BM (φ y)) (x u v : E3) :
    toH P (fun ω => six (fun y => φ y ω) x u v) =
      toH P (fun ω => φ x ω * φ (x + u) ω) + toH P (fun ω => φ x ω * φ (x + v) ω) +
        toH P (fun ω => φ x ω * φ (x + u + v) ω) + toH P (fun ω => φ (x + u) ω * φ (x + v) ω) +
        toH P (fun ω => φ (x + u) ω * φ (x + u + v) ω) +
        toH P (fun ω => φ (x + v) ω * φ (x + u + v) ω) := by
  have b : ∀ a b, BM (fun ω => φ a ω * φ b ω) := fun a b => (hφ a).mul (hφ b)
  simp only [six]
  rw [toH_add (((((b _ _).add (b _ _)).add (b _ _)).add (b _ _)).add (b _ _)) (b _ _),
    toH_add ((((b _ _).add (b _ _)).add (b _ _)).add (b _ _)) (b _ _),
    toH_add (((b _ _).add (b _ _)).add (b _ _)) (b _ _),
    toH_add ((b _ _).add (b _ _)) (b _ _), toH_add (b _ _) (b _ _)]

theorem integral_mul_six {G : (E3 → Bool) → ℝ} (hG : BM G) {φ : E3 → (E3 → Bool) → ℝ}
    (hφ : ∀ y, BM (φ y)) (x u v : E3) :
    ∫ ω, G ω * six (fun y => φ y ω) x u v ∂P =
      ∫ ω, G ω * (φ x ω * φ (x + u) ω) ∂P + ∫ ω, G ω * (φ x ω * φ (x + v) ω) ∂P +
        ∫ ω, G ω * (φ x ω * φ (x + u + v) ω) ∂P +
        ∫ ω, G ω * (φ (x + u) ω * φ (x + v) ω) ∂P +
        ∫ ω, G ω * (φ (x + u) ω * φ (x + u + v) ω) ∂P +
        ∫ ω, G ω * (φ (x + v) ω * φ (x + u + v) ω) ∂P := by
  have b : ∀ a b, BM (fun ω => φ a ω * φ b ω) := fun a b => (hφ a).mul (hφ b)
  rw [← inner_toH hG (bm_six hφ x u v), toH_six hφ, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right, inner_add_right, inner_toH hG (b _ _),
    inner_toH hG (b _ _), inner_toH hG (b _ _), inner_toH hG (b _ _), inner_toH hG (b _ _),
    inner_toH hG (b _ _)]

/-- The six pair products of a generic square have the same test integrals for the spins and
for the continuous parts. -/
theorem integral_mul_six_eq {E : Set E3}
    (hE : ∀ x y : E3, y - x ∉ E → ∀ G ∈ polyF P,
      ∫ ω, G ω * (sf x ω * sf y ω) ∂P = ∫ ω, G ω * (Fb P x ω * Fb P y ω) ∂P)
    {G : (E3 → Bool) → ℝ} (hG : G ∈ polyF P) {x u v : E3}
    (hgen : u ∉ E ∧ v ∉ E ∧ u + v ∉ E ∧ u - v ∉ E) :
    ∫ ω, G ω * six (fun y => sf y ω) x u v ∂P =
      ∫ ω, G ω * six (fun y => Fb P y ω) x u v ∂P := by
  have bG := bm_of_mem_polyF hG
  have e1 : x + u - x = u := by abel
  have e2 : x + v - x = v := by abel
  have e3 : x + u + v - x = u + v := by abel
  have e4 : x + u - (x + v) = u - v := by abel
  have e5 : x + u + v - (x + u) = v := by abel
  have e6 : x + u + v - (x + v) = u := by abel
  have h4 := hE (x + v) (x + u) (by rw [e4]; exact hgen.2.2.2) G hG
  have c1 : ∀ ω, sf (x + v) ω * sf (x + u) ω = sf (x + u) ω * sf (x + v) ω := fun ω =>
    mul_comm _ _
  have c2 : ∀ ω, Fb P (x + v) ω * Fb P (x + u) ω = Fb P (x + u) ω * Fb P (x + v) ω := fun ω =>
    mul_comm _ _
  simp only [c1, c2] at h4
  rw [integral_mul_six bG bm_sf, integral_mul_six bG (fun y => bm_Fb (P := P) y),
    hE x (x + u) (by rw [e1]; exact hgen.1) G hG,
    hE x (x + v) (by rw [e2]; exact hgen.2.1) G hG,
    hE x (x + u + v) (by rw [e3]; exact hgen.2.2.1) G hG, h4,
    hE (x + u) (x + u + v) (by rw [e5]; exact hgen.2.1) G hG,
    hE (x + v) (x + u + v) (by rw [e6]; exact hgen.1) G hG]

theorem six_mem_polyF (x u v : E3) : (fun ω => six (fun y => Fb P y ω) x u v) ∈ polyF P := by
  have b : ∀ a b, (fun ω => Fb P a ω * Fb P b ω) ∈ polyF P := fun a b =>
    polyF_mul (Fb_mem_polyF a) (Fb_mem_polyF b)
  simp only [six]
  exact polyF_add (polyF_add (polyF_add (polyF_add (polyF_add (b _ _) (b _ _)) (b _ _))
    (b _ _)) (b _ _)) (b _ _)

/-! ### The pointwise inequality -/

theorem neg_half_six_spin (ω : E3 → Bool) {x u v : E3} (hne : ¬Mono ω x u v) :
    -(1 / 2 : ℝ) * six (fun y => spin (ω y)) x u v =
      if spin (ω x) + spin (ω (x + u)) + spin (ω (x + v)) + spin (ω (x + u + v)) = 0
      then 1 else 0 := by
  have := even_split_indicator (spin_cases (ω x)) (spin_cases (ω (x + u)))
    (spin_cases (ω (x + v))) (spin_cases (ω (x + u + v))) (fun hh => hne
      ⟨(spin_injective hh.1).symm, (spin_injective (hh.1.trans hh.2.1)).symm,
        (spin_injective (hh.1.trans (hh.2.1.trans hh.2.2))).symm⟩)
  simpa only [six] using this

/-- **Step 5 of Theorem 12, pointwise.**  If none of the twelve gadget squares is
monochromatic, the indicator that the endpoints disagree is at most the number of gadget
squares that are split two-to-two. -/
theorem gadget_pointwise (ω : E3 → Bool) {p d : E3} {x u v : Fin 3 × Bool × Bool → E3}
    (hpar : ∀ col : E3 → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d))
    (hav : ∀ g, ¬Mono ω (x g) (u g) (v g)) :
    (1 - spin (ω p) * spin (ω (p + d))) / 2 ≤
      ∑ g, -(1 / 2 : ℝ) * six (fun y => spin (ω y)) (x g) (u g) (v g) := by
  have hterm : ∀ g, 0 ≤ -(1 / 2 : ℝ) * six (fun y => spin (ω y)) (x g) (u g) (v g) := fun g => by
    rw [neg_half_six_spin ω (hav g)]
    split_ifs <;> norm_num
  by_cases hne : ω p = ω (p + d)
  · have h0 : (1 - spin (ω p) * spin (ω (p + d))) / 2 = 0 := by
      rw [← hne]
      rcases spin_cases (ω p) with h1 | h1 <;> rw [h1] <;> norm_num
    rw [h0]
    exact Finset.sum_nonneg fun g _ => hterm g
  · obtain ⟨g, hg⟩ := exists_balanced_square ω hpar hne hav
    have h1 : (1 - spin (ω p) * spin (ω (p + d))) / 2 ≤ 1 := by
      rcases spin_cases (ω p) with h1 | h1 <;> rcases spin_cases (ω (p + d)) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have h2 : -(1 / 2 : ℝ) * six (fun y => spin (ω y)) (x g) (u g) (v g) = 1 := by
      rw [neg_half_six_spin ω (hav g)]
      simp [hg]
    calc (1 - spin (ω p) * spin (ω (p + d))) / 2 ≤ 1 := h1
      _ = -(1 / 2 : ℝ) * six (fun y => spin (ω y)) (x g) (u g) (v g) := h2.symm
      _ ≤ ∑ g, -(1 / 2 : ℝ) * six (fun y => spin (ω y)) (x g) (u g) (v g) :=
          Finset.single_le_sum (fun g _ => hterm g) (Finset.mem_univ g)

/-! ### Testing against polynomials -/

theorem integral_test {G : (E3 → Bool) → ℝ} (hG : BM G) {φ : E3 → (E3 → Bool) → ℝ}
    (hφ : ∀ y, BM (φ y)) (p d : E3) (x u v : Fin 3 × Bool × Bool → E3) :
    ∫ ω, G ω * ((∑ g, -(1 / 2 : ℝ) * six (fun y => φ y ω) (x g) (u g) (v g)) -
        (1 - φ p ω * φ (p + d) ω) / 2) ∂P =
      (∑ g, -(1 / 2 : ℝ) * ∫ ω, G ω * six (fun y => φ y ω) (x g) (u g) (v g) ∂P) -
        (∫ ω, G ω ∂P - ∫ ω, G ω * (φ p ω * φ (p + d) ω) ∂P) / 2 := by
  have i6 : ∀ g, Integrable (fun ω => G ω * six (fun y => φ y ω) (x g) (u g) (v g)) P :=
    fun g => (hG.mul (bm_six hφ _ _ _)).integrable P
  have iG : Integrable G P := hG.integrable P
  have iP : Integrable (fun ω => G ω * (φ p ω * φ (p + d) ω)) P :=
    (hG.mul ((hφ p).mul (hφ (p + d)))).integrable P
  have e : ∀ ω, G ω * ((∑ g, -(1 / 2 : ℝ) * six (fun y => φ y ω) (x g) (u g) (v g)) -
        (1 - φ p ω * φ (p + d) ω) / 2) =
      (∑ g, -(1 / 2 : ℝ) * (G ω * six (fun y => φ y ω) (x g) (u g) (v g))) -
        (G ω - G ω * (φ p ω * φ (p + d) ω)) / 2 := by
    intro ω
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun g _ => by ring
    · ring
  have iS : Integrable (fun ω => ∑ g, -(1 / 2 : ℝ) *
      (G ω * six (fun y => φ y ω) (x g) (u g) (v g))) P :=
    integrable_finsetSum _ fun g _ => (i6 g).const_mul _
  have iD0 : Integrable (fun ω => G ω - G ω * (φ p ω * φ (p + d) ω)) P := iG.sub iP
  have iD : Integrable (fun ω => (G ω - G ω * (φ p ω * φ (p + d) ω)) / 2) P := iD0.div_const 2
  simp only [e]
  rw [integral_sub iS iD, integral_finsetSum _ fun g _ => (i6 g).const_mul _, integral_div,
    integral_sub iG iP]
  simp only [integral_const_mul]

/-- **Step 5 of Theorem 12 at a fixed gadget** (the conditional union bound).  Almost
surely, `(1 - F_p F_{p+d}) / 2 ≤ ∑_g -(1/2) ∑_{i<j} F_{g,i} F_{g,j}`. -/
theorem gadget_test (h : IsRadialLaw P ν) {E : Set E3}
    (hE : ∀ x y : E3, y - x ∉ E → ∀ G ∈ polyF P,
      ∫ ω, G ω * (sf x ω * sf y ω) ∂P = ∫ ω, G ω * (Fb P x ω * Fb P y ω) ∂P)
    {p d : E3} {x u v : Fin 3 × Bool × Bool → E3} (hd : d ∉ E)
    (hunit : ∀ g, ‖u g‖ = 1 ∧ ‖v g‖ = 1 ∧ ⟪u g, v g⟫_ℝ = 0)
    (hgen : ∀ g, u g ∉ E ∧ v g ∉ E ∧ u g + v g ∉ E ∧ u g - v g ∉ E)
    (hpar : ∀ col : E3 → ZMod 2, ∑ g, par col (x g) (u g) (v g) = col p + col (p + d)) :
    ∀ᵐ ω ∂P, (1 - Fb P p ω * Fb P (p + d) ω) / 2 ≤
      ∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x g) (u g) (v g) := by
  have hZmem : (fun ω => (∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x g) (u g) (v g)) -
      (1 - Fb P p ω * Fb P (p + d) ω) / 2) ∈ polyF P :=
    polyF_sub (polyF_sum _ fun g _ => polyF_const_mul _ (six_mem_polyF _ _ _))
      (polyF_div_const (polyF_sub (polyF_const 1)
        (polyF_mul (Fb_mem_polyF p) (Fb_mem_polyF (p + d)))) 2)
  have hav : ∀ᵐ ω ∂P, ∀ g, ¬Mono ω (x g) (u g) (v g) :=
    ae_all_iff.mpr fun g => h.avoids _ _ _ (hunit g).1 (hunit g).2.1 (hunit g).2.2
  have key := ae_nonneg_of_forall_poly hZmem (fun G hG hG0 => ?_)
  · filter_upwards [key] with ω hω
    linarith
  · have bG := bm_of_mem_polyF hG
    have eF := integral_test (P := P) bG (fun y => bm_Fb (P := P) y) p d x u v
    have eS := integral_test (P := P) bG bm_sf p d x u v
    have e6 : ∀ g, ∫ ω, G ω * six (fun y => sf y ω) (x g) (u g) (v g) ∂P =
        ∫ ω, G ω * six (fun y => Fb P y ω) (x g) (u g) (v g) ∂P := fun g =>
      integral_mul_six_eq hE hG (hgen g)
    have eP : ∫ ω, G ω * (sf p ω * sf (p + d) ω) ∂P =
        ∫ ω, G ω * (Fb P p ω * Fb P (p + d) ω) ∂P :=
      hE p (p + d) (by rw [add_sub_cancel_left]; exact hd) G hG
    have eq : ∫ ω, G ω * ((∑ g, -(1 / 2 : ℝ) * six (fun y => Fb P y ω) (x g) (u g) (v g)) -
          (1 - Fb P p ω * Fb P (p + d) ω) / 2) ∂P =
        ∫ ω, G ω * ((∑ g, -(1 / 2 : ℝ) * six (fun y => sf y ω) (x g) (u g) (v g)) -
          (1 - sf p ω * sf (p + d) ω) / 2) ∂P := by
      rw [eF, eS]
      simp only [e6, eP]
    rw [eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hav] with ω hω
    have hpw := gadget_pointwise ω hpar hω
    refine mul_nonneg (hG0 ω) ?_
    simp only [sf]
    linarith

end UnitSquare
