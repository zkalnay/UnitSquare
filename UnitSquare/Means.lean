module

public import UnitSquare.SpinLaw
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Means on bounded functions

Auxiliary material for Proposition 10.  A *mean* on an index set `I` is a positive, normalised
linear functional on the bounded real functions on `I` (`IsMean`).  Means replace the
compactness arguments of the paper:

* `umean 𝒰 f`, the limit of a bounded function along an ultrafilter, is a mean
  (`isMean_umean`); it is used for "choose a convergent subsequence / a cluster point";
* every commutative group has a translation-invariant mean (`exists_invariant_mean`); this is
  the "translation-invariant finitely additive probability" of Step 3 of Proposition 10.  It is
  the ultrafilter limit of the iterated Cesàro averages `avgL N l` over `0, d, …, N d` for the
  directions `d` in a finite list `l`, which change by at most `2 B / (N + 1)` under each of
  these shifts.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace UnitSquare

/-! ### Bounded functions and means -/

/-- A bounded real function. -/
def BddFun {I : Type*} (f : I → ℝ) : Prop := ∃ B : ℝ, ∀ i, |f i| ≤ B

namespace BddFun

variable {I : Type*} {f g : I → ℝ}

theorem const (c : ℝ) : BddFun (fun _ : I => c) := ⟨|c|, fun _ => le_rfl⟩

theorem add (hf : BddFun f) (hg : BddFun g) : BddFun (fun i => f i + g i) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  exact ⟨B + C, fun i => (abs_add_le _ _).trans (add_le_add (hB i) (hC i))⟩

theorem const_mul (c : ℝ) (hf : BddFun f) : BddFun (fun i => c * f i) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨|c| * B, fun i => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg c)⟩

theorem sub (hf : BddFun f) (hg : BddFun g) : BddFun (fun i => f i - g i) := by
  have e : (fun i => f i - g i) = fun i => f i + (-1) * g i := by
    funext i
    ring
  rw [e]
  exact hf.add (hg.const_mul (-1))

theorem sum {κ : Type*} (s : Finset κ) {F : κ → I → ℝ} (h : ∀ k ∈ s, BddFun (F k)) :
    BddFun (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (I := I) (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem of_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : I → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (A : Set Ω) : BddFun (fun i => (μ i).real A) :=
  ⟨1, fun i => by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one⟩

end BddFun

/-- A mean: a positive normalised linear functional on bounded real functions. -/
structure IsMean {I : Type*} (Λ : (I → ℝ) → ℝ) : Prop where
  add : ∀ f g : I → ℝ, BddFun f → BddFun g → Λ (fun i => f i + g i) = Λ f + Λ g
  smul : ∀ (c : ℝ) (f : I → ℝ), BddFun f → Λ (fun i => c * f i) = c * Λ f
  nonneg : ∀ f : I → ℝ, BddFun f → (∀ i, 0 ≤ f i) → 0 ≤ Λ f
  one : Λ (fun _ => 1) = 1

namespace IsMean

variable {I : Type*} {Λ : (I → ℝ) → ℝ} {f g : I → ℝ}

theorem const (h : IsMean Λ) (c : ℝ) : Λ (fun _ => c) = c := by
  have h1 := h.smul c (fun _ => 1) (BddFun.const 1)
  simpa [h.one] using h1

theorem zero (h : IsMean Λ) : Λ (fun _ => 0) = 0 := h.const 0

theorem sub (h : IsMean Λ) (hf : BddFun f) (hg : BddFun g) :
    Λ (fun i => f i - g i) = Λ f - Λ g := by
  have e : (fun i => f i - g i) = fun i => f i + (-1) * g i := by
    funext i
    ring
  rw [e, h.add f _ hf (hg.const_mul (-1)), h.smul (-1) g hg]
  ring

theorem mono (h : IsMean Λ) (hf : BddFun f) (hg : BddFun g) (hle : ∀ i, f i ≤ g i) :
    Λ f ≤ Λ g := by
  have h1 := h.nonneg (fun i => g i - f i) (hg.sub hf) (fun i => sub_nonneg.mpr (hle i))
  rw [h.sub hg hf] at h1
  linarith

theorem sum (h : IsMean Λ) {κ : Type*} (s : Finset κ) {F : κ → I → ℝ}
    (hF : ∀ k ∈ s, BddFun (F k)) : Λ (fun i => ∑ k ∈ s, F k i) = ∑ k ∈ s, Λ (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert a s ha ih =>
    have h1 : ∀ k ∈ s, BddFun (F k) := fun k hk => hF k (mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [h.add _ _ (hF a (mem_insert_self a s)) (BddFun.sum s h1), ih h1]

theorem abs_le (h : IsMean Λ) {B : ℝ} (hB : ∀ i, |f i| ≤ B) : |Λ f| ≤ B := by
  have hf : BddFun f := ⟨B, hB⟩
  have h1 := h.mono (BddFun.const (-B)) hf fun i => (_root_.abs_le.mp (hB i)).1
  have h2 := h.mono hf (BddFun.const B) fun i => (_root_.abs_le.mp (hB i)).2
  rw [h.const] at h1 h2
  exact _root_.abs_le.mpr ⟨h1, h2⟩

/-- The iterated mean over a product of index sets. -/
theorem prod {J : Type*} {Λ₂ : (J → ℝ) → ℝ} (h : IsMean Λ) (h₂ : IsMean Λ₂) :
    IsMean (fun F : J × I → ℝ => Λ₂ (fun j => Λ (fun i => F (j, i)))) where
  add F G hF hG := by
    obtain ⟨B, hB⟩ := hF
    obtain ⟨C, hC⟩ := hG
    have e : (fun j => Λ (fun i => F (j, i) + G (j, i))) =
        fun j => Λ (fun i => F (j, i)) + Λ (fun i => G (j, i)) := by
      funext j
      exact h.add _ _ ⟨B, fun i => hB (j, i)⟩ ⟨C, fun i => hC (j, i)⟩
    show Λ₂ (fun j => Λ (fun i => F (j, i) + G (j, i))) = _
    rw [e]
    exact h₂.add _ _ ⟨B, fun j => h.abs_le fun i => hB (j, i)⟩
      ⟨C, fun j => h.abs_le fun i => hC (j, i)⟩
  smul c F hF := by
    obtain ⟨B, hB⟩ := hF
    have e : (fun j => Λ (fun i => c * F (j, i))) = fun j => c * Λ (fun i => F (j, i)) := by
      funext j
      exact h.smul c _ ⟨B, fun i => hB (j, i)⟩
    show Λ₂ (fun j => Λ (fun i => c * F (j, i))) = _
    rw [e]
    exact h₂.smul c _ ⟨B, fun j => h.abs_le fun i => hB (j, i)⟩
  nonneg F hF hnn := by
    obtain ⟨B, hB⟩ := hF
    exact h₂.nonneg _ ⟨B, fun j => h.abs_le fun i => hB (j, i)⟩ fun j =>
      h.nonneg _ ⟨B, fun i => hB (j, i)⟩ fun i => hnn (j, i)
  one := by
    show Λ₂ (fun _ => Λ (fun _ => 1)) = 1
    rw [h.one, h₂.one]

end IsMean

/-- A convex combination of two values is a mean on a two-point set. -/
theorem isMean_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsMean (fun f : Bool → ℝ => s * f true + (1 - s) * f false) where
  add f g _ _ := by ring
  smul c f _ := by ring
  nonneg f _ hnn := add_nonneg (mul_nonneg hs0 (hnn true)) (mul_nonneg (by linarith) (hnn false))
  one := by ring

/-! ### Limits along an ultrafilter -/

/-- The limit of a real function along an ultrafilter. -/
noncomputable def umean {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ :=
  (𝒰 : Filter I).limUnder f

variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}

theorem tendsto_umean (𝒰 : Ultrafilter I) (hf : BddFun f) : Tendsto f 𝒰 (𝓝 (umean 𝒰 f)) := by
  obtain ⟨B, hB⟩ := hf
  have hmap : ((𝒰.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [Filter.le_principal_iff, Ultrafilter.coe_map]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun i => abs_le.mp (hB i))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) hmap
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem umean_eq_of_tendsto {x : ℝ} (h : Tendsto f 𝒰 (𝓝 x)) : umean 𝒰 f = x :=
  h.limUnder_eq

theorem umean_eq_of_eventually {c : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), f i = c) : umean 𝒰 f = c :=
  umean_eq_of_tendsto (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm))

theorem isMean_umean (𝒰 : Ultrafilter I) : IsMean (umean 𝒰) where
  add _ _ hf hg := umean_eq_of_tendsto ((tendsto_umean 𝒰 hf).add (tendsto_umean 𝒰 hg))
  smul c _ hf := umean_eq_of_tendsto ((tendsto_umean 𝒰 hf).const_mul c)
  nonneg _ hf hnn := ge_of_tendsto' (tendsto_umean 𝒰 hf) hnn
  one := umean_eq_of_tendsto tendsto_const_nhds

/-! ### Invariant means on commutative groups -/

section InvariantMean

variable {G : Type*} [AddCommGroup G]

/-- The average of `g` over `t, t + d, …, t + N d`. -/
noncomputable def avg1 (N : ℕ) (d : G) (g : G → ℝ) (t : G) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ k ∈ range (N + 1), g (t + k • d)

/-- Iterated averages along the directions of a list. -/
noncomputable def avgL (N : ℕ) : List G → (G → ℝ) → G → ℝ
  | [], g => g
  | d :: l, g => avg1 N d (avgL N l g)

theorem avg1_add (N : ℕ) (d : G) (g h : G → ℝ) :
    avg1 N d (fun t => g t + h t) = fun t => avg1 N d g t + avg1 N d h t := by
  funext t
  simp only [avg1, sum_add_distrib, mul_add]

theorem avg1_const_mul (N : ℕ) (d : G) (c : ℝ) (g : G → ℝ) :
    avg1 N d (fun t => c * g t) = fun t => c * avg1 N d g t := by
  funext t
  simp only [avg1, ← mul_sum]
  ring

theorem avg1_const (N : ℕ) (d : G) (c : ℝ) : avg1 N d (fun _ => c) = fun _ => c := by
  funext t
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp only [avg1, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem abs_avg1_le {N : ℕ} {d : G} {g : G → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B) (t : G) :
    |avg1 N d g t| ≤ B := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [avg1, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
  calc ((N : ℝ) + 1)⁻¹ * |∑ k ∈ range (N + 1), g (t + k • d)|
      ≤ ((N : ℝ) + 1)⁻¹ * ∑ _k ∈ range (N + 1), B :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hB _))
          (inv_nonneg.mpr hN.le)
    _ = B := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        field_simp

theorem avg1_nonneg {N : ℕ} {d : G} {g : G → ℝ} (hg : ∀ t, 0 ≤ g t) (t : G) :
    0 ≤ avg1 N d g t :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (sum_nonneg fun k _ => hg _)

theorem avg1_shift (N : ℕ) (d : G) (g : G → ℝ) (s : G) :
    avg1 N d (fun t => g (t + s)) = fun t => avg1 N d g (t + s) := by
  funext t
  simp only [avg1]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [add_right_comm]

theorem avg1_telescope (N : ℕ) (d : G) (g : G → ℝ) (t : G) :
    avg1 N d g (t + d) - avg1 N d g t = ((N : ℝ) + 1)⁻¹ * (g (t + (N + 1) • d) - g t) := by
  have h1 : ∀ k : ℕ, g (t + d + k • d) = g (t + (k + 1) • d) := fun k => by
    rw [succ_nsmul, add_assoc, add_comm d]
  have h2 := Finset.sum_range_sub (fun k : ℕ => g (t + k • d)) (N + 1)
  simp only [zero_nsmul, add_zero] at h2
  simp only [avg1, h1]
  rw [← mul_sub, ← sum_sub_distrib, h2]

theorem avgL_add (N : ℕ) (l : List G) (g h : G → ℝ) :
    avgL N l (fun t => g t + h t) = fun t => avgL N l g t + avgL N l h t := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [avgL, ih, avg1_add]

theorem avgL_const_mul (N : ℕ) (l : List G) (c : ℝ) (g : G → ℝ) :
    avgL N l (fun t => c * g t) = fun t => c * avgL N l g t := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [avgL, ih, avg1_const_mul]

theorem avgL_const (N : ℕ) (l : List G) (c : ℝ) : avgL N l (fun _ => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [avgL, ih, avg1_const]

theorem abs_avgL_le {N : ℕ} (l : List G) {g : G → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B) (t : G) :
    |avgL N l g t| ≤ B := by
  induction l generalizing t with
  | nil => exact hB t
  | cons d l ih => exact abs_avg1_le ih t

theorem avgL_nonneg {N : ℕ} (l : List G) {g : G → ℝ} (hg : ∀ t, 0 ≤ g t) (t : G) :
    0 ≤ avgL N l g t := by
  induction l generalizing t with
  | nil => exact hg t
  | cons d l ih => exact avg1_nonneg ih t

theorem avgL_shift (N : ℕ) (l : List G) (g : G → ℝ) (s : G) :
    avgL N l (fun t => g (t + s)) = fun t => avgL N l g (t + s) := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [avgL, ih, avg1_shift]

/-- Iterated averages are almost invariant under the shifts by the listed directions. -/
theorem abs_avgL_shift_sub_le {N : ℕ} {l : List G} {g : G → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B)
    {d : G} (hd : d ∈ l) (t : G) :
    |avgL N l g (t + d) - avgL N l g t| ≤ 2 * B / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  induction l generalizing t with
  | nil => simp at hd
  | cons d' l ih =>
    by_cases hdd : d = d'
    · subst hdd
      have hb := abs_avgL_le (N := N) l hB
      simp only [avgL]
      rw [avg1_telescope, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
      have h1 := abs_le.mp (hb (t + (N + 1) • d))
      have h2 := abs_le.mp (hb t)
      rw [abs_le]
      constructor <;> linarith
    · have hd' : d ∈ l := by
        rcases List.mem_cons.mp hd with h | h
        · exact absurd h hdd
        · exact h
      have ih' := ih hd'
      have hN' : ((N : ℝ) + 1) ≠ 0 := hN.ne'
      have e : avg1 N d' (avgL N l g) (t + d) - avg1 N d' (avgL N l g) t =
          ((N : ℝ) + 1)⁻¹ * ∑ k ∈ range (N + 1),
            (avgL N l g (t + k • d' + d) - avgL N l g (t + k • d')) := by
        simp only [avg1, sum_sub_distrib, mul_sub]
        congr 2
        refine sum_congr rfl fun k _ => ?_
        rw [add_right_comm]
      simp only [avgL]
      rw [e, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
      calc ((N : ℝ) + 1)⁻¹ *
            |∑ k ∈ range (N + 1), (avgL N l g (t + k • d' + d) - avgL N l g (t + k • d'))|
          ≤ ((N : ℝ) + 1)⁻¹ * ∑ _k ∈ range (N + 1), 2 * B / ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ih' _))
              (inv_nonneg.mpr hN.le)
        _ = 2 * B / ((N : ℝ) + 1) := by
            simp only [sum_const, card_range, nsmul_eq_mul]
            push_cast
            field_simp

/-- **Invariant means.**  Every commutative group carries a translation-invariant mean. -/
theorem exists_invariant_mean (G : Type*) [AddCommGroup G] :
    ∃ M : (G → ℝ) → ℝ, IsMean M ∧
      ∀ g : G → ℝ, BddFun g → ∀ s : G, M (fun t => g (t + s)) = M g := by
  classical
  let 𝒰 : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have hU := isMean_umean 𝒰
  have hb : ∀ g : G → ℝ, BddFun g →
      BddFun (fun i : Finset G × ℕ => avgL i.2 i.1.toList g 0) := fun g hg => by
    obtain ⟨B, hB⟩ := hg
    exact ⟨B, fun i => abs_avgL_le _ hB 0⟩
  refine ⟨fun g => umean 𝒰 (fun i => avgL i.2 i.1.toList g 0), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g h hg hh
    simp only [avgL_add]
    exact hU.add _ _ (hb g hg) (hb h hh)
  · intro c g hg
    simp only [avgL_const_mul]
    exact hU.smul c _ (hb g hg)
  · intro g hg hnn
    exact hU.nonneg _ (hb g hg) fun i => avgL_nonneg _ hnn 0
  · simp only [avgL_const]
    exact hU.one
  · intro g hg s
    obtain ⟨B, hB⟩ := hg
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hgs : BddFun fun t => g (t + s) := ⟨B, fun t => hB _⟩
    have hdiff : Tendsto (fun i : Finset G × ℕ =>
        avgL i.2 i.1.toList (fun t => g (t + s)) 0 - avgL i.2 i.1.toList g 0) 𝒰 (𝓝 0) := by
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / ε)
      filter_upwards [eventually_ge_atTop (({s} : Finset G), N₀)] with i hi
      have hs : s ∈ i.1.toList := Finset.mem_toList.mpr (hi.1 (mem_singleton_self s))
      have hN : (N₀ : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hi.2
      have hle := abs_avgL_shift_sub_le (N := i.2) hB hs 0
      rw [Real.dist_eq, sub_zero, avgL_shift]
      have hpos : (0 : ℝ) < (i.2 : ℝ) + 1 := by positivity
      have h1 : 2 * B / ((i.2 : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hN₀
        nlinarith
      exact lt_of_le_of_lt hle h1
    have h0 := umean_eq_of_tendsto hdiff
    rw [hU.sub (hb _ hgs) (hb g ⟨B, hB⟩)] at h0
    linarith

end InvariantMean

end UnitSquare
