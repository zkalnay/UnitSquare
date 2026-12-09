module

public import UnitSquare.Theorem3
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The law of a Haar-random frame is invariant on both sides

`IsHaarFrame ρ` asks for invariance of `ρ` under `p ↦ (R p₁, R p₂, R p₃)`, that is, under
multiplication of the random orthogonal matrix on the left.  The harmonic expansion needs
invariance on the right: for an orthonormal triple of coordinate vectors `(a, b, c)` the map
`p ↦ (p a, p b, p c)` preserves `ρ` (`IsHaarFrame.map_act`).

This is the unimodularity of the compact group `O(3)`.  The proof is the usual one: with
`ρ'` the image of `ρ` under transposition, `ρ'` is right invariant, and a left invariant
probability measure equals a right invariant one by Tonelli's theorem.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace UnitSquare

/-! ### Coordinates -/

/-- The coordinates of a vector of `ℝ³`. -/
def coords (x : E3) : Coord := fun i => x i

/-- The vector of `ℝ³` with given coordinates. -/
def ofCoords (a : Coord) : E3 := WithLp.toLp 2 a

@[simp] theorem coords_ofCoords (a : Coord) : coords (ofCoords a) = a := rfl

@[simp] theorem ofCoords_apply (a : Coord) (i : Fin 3) : ofCoords a i = a i := rfl

@[simp] theorem coords_apply (x : E3) (i : Fin 3) : coords x i = x i := rfl

theorem inner_ofCoords (a b : Coord) : ⟪ofCoords a, ofCoords b⟫_ℝ = dot a b := by
  rw [inner_E3]; rfl

theorem inner_eq_dot_coords (x y : E3) : ⟪x, y⟫_ℝ = dot (coords x) (coords y) := by
  rw [inner_E3]; rfl

theorem continuous_coord (i : Fin 3) : Continuous fun x : E3 => x i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

theorem continuous_ofCoords : Continuous ofCoords := PiLp.continuous_toLp 2 _

/-- A triple of coordinate vectors which is orthonormal for `dot`. -/
structure IsCoordFrame (a b c : Coord) : Prop where
  aa : dot a a = 1
  bb : dot b b = 1
  cc : dot c c = 1
  ab : dot a b = 0
  ac : dot a c = 0
  bc : dot b c = 0

theorem IsCoordFrame.isFrame {a b c : Coord} (h : IsCoordFrame a b c) :
    IsFrame (ofCoords a) (ofCoords b) (ofCoords c) := by
  have hn : ∀ x : Coord, dot x x = 1 → ‖ofCoords x‖ = 1 := fun x hx =>
    eq_one_of_sq_eq_one (norm_nonneg _)
      (by rw [← real_inner_self_eq_norm_sq, inner_ofCoords, hx])
  exact ⟨hn a h.aa, hn b h.bb, hn c h.cc, by rw [inner_ofCoords, h.ab],
    by rw [inner_ofCoords, h.ac], by rw [inner_ofCoords, h.bc]⟩

/-! ### Products and transposes of triples -/

/-- The triple with coordinates `(a, b, c)` in the triple `p`.  If `p` is the frame of an
orthogonal matrix `M`, this is the frame of `M N`, where `N` has columns `a, b, c`. -/
noncomputable def act (p : E3 × E3 × E3) (a b c : Coord) : E3 × E3 × E3 :=
  (frameVec p a, frameVec p b, frameVec p c)

@[simp] theorem act_fst (p : E3 × E3 × E3) (a b c : Coord) : (act p a b c).1 = frameVec p a := rfl

@[simp] theorem act_snd_fst (p : E3 × E3 × E3) (a b c : Coord) :
    (act p a b c).2.1 = frameVec p b := rfl

@[simp] theorem act_snd_snd (p : E3 × E3 × E3) (a b c : Coord) :
    (act p a b c).2.2 = frameVec p c := rfl

/-- The product of two triples (matrix product of the matrices of columns). -/
noncomputable def tmul (p q : E3 × E3 × E3) : E3 × E3 × E3 :=
  act p (coords q.1) (coords q.2.1) (coords q.2.2)

/-- The transpose of a triple. -/
def transp (p : E3 × E3 × E3) : E3 × E3 × E3 :=
  (ofCoords ![p.1 0, p.2.1 0, p.2.2 0], ofCoords ![p.1 1, p.2.1 1, p.2.2 1],
    ofCoords ![p.1 2, p.2.1 2, p.2.2 2])

theorem transp_transp (p : E3 × E3 × E3) : transp (transp p) = p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> rfl

theorem transp_tmul (p q : E3 × E3 × E3) : transp (tmul p q) = tmul (transp q) (transp p) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;>
    simp [transp, tmul, act, frameVec, fromCoord, coords, ofCoords] <;> ring

theorem tmul_ofCoords (p : E3 × E3 × E3) (a b c : Coord) :
    tmul p (ofCoords a, ofCoords b, ofCoords c) = act p a b c := rfl

theorem continuous_tmul : Continuous fun x : (E3 × E3 × E3) × (E3 × E3 × E3) => tmul x.1 x.2 := by
  have h := continuous_coord
  unfold tmul act frameVec fromCoord coords
  fun_prop

theorem continuous_transp : Continuous transp := by
  have h := continuous_coord
  have hv : ∀ f g k : E3 × E3 × E3 → ℝ, Continuous f → Continuous g → Continuous k →
      Continuous fun p => ofCoords ![f p, g p, k p] := by
    intro f g k hf hg hk
    refine continuous_ofCoords.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact hg
    · exact hk
  unfold transp
  refine (hv _ _ _ ?_ ?_ ?_).prodMk ((hv _ _ _ ?_ ?_ ?_).prodMk (hv _ _ _ ?_ ?_ ?_)) <;> fun_prop

theorem measurable_tmul_left (g : E3 × E3 × E3) : Measurable fun h => tmul g h :=
  (continuous_tmul.comp (Continuous.prodMk_right g)).measurable

theorem measurable_tmul_right (h : E3 × E3 × E3) : Measurable fun g => tmul g h :=
  (continuous_tmul.comp (Continuous.prodMk_left h)).measurable

theorem measurable_act (a b c : Coord) : Measurable fun p : E3 × E3 × E3 => act p a b c :=
  (measurable_frameVec a).prodMk ((measurable_frameVec b).prodMk (measurable_frameVec c))

/-! ### Frames -/

/-- The rows of the matrix of an orthonormal triple are orthonormal. -/
theorem IsFrame.row {u v w : E3} (h : IsFrame u v w) (i j : Fin 3) :
    u i * u j + v i * v j + w i * w j = if i = j then 1 else 0 := by
  have huu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    rw [← inner_E3, real_inner_self_eq_norm_sq, h.normA]; norm_num
  have hvv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    rw [← inner_E3, real_inner_self_eq_norm_sq, h.normB]; norm_num
  have hww : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by
    rw [← inner_E3, real_inner_self_eq_norm_sq, h.normN]; norm_num
  have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by rw [← inner_E3]; exact h.AB
  have huw : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by rw [← inner_E3]; exact h.An
  have hvw : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by rw [← inner_E3]; exact h.Bn
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2]
  have hcol : A.transpose * A = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hrow : A * A.transpose = 1 := mul_eq_one_comm.mp hcol
  have hij := congrFun (congrFun hrow i) j
  fin_cases i <;> fin_cases j <;>
    simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using hij

theorem isFrame_transp {p : E3 × E3 × E3} (h : IsFrame p.1 p.2.1 p.2.2) :
    IsFrame (transp p).1 (transp p).2.1 (transp p).2.2 := by
  have hc : IsCoordFrame ![p.1 0, p.2.1 0, p.2.2 0] ![p.1 1, p.2.1 1, p.2.2 1]
      ![p.1 2, p.2.1 2, p.2.2 2] := by
    constructor
    · simpa using h.row 0 0
    · simpa using h.row 1 1
    · simpa using h.row 2 2
    · simpa using h.row 0 1
    · simpa using h.row 0 2
    · simpa using h.row 1 2
  exact hc.isFrame

theorem isFrame_act {p : E3 × E3 × E3} (hp : IsFrame p.1 p.2.1 p.2.2) {a b c : Coord}
    (hq : IsCoordFrame a b c) :
    IsFrame (act p a b c).1 (act p a b c).2.1 (act p a b c).2.2 :=
  ⟨norm_fromCoord_eq_one hp hq.aa, norm_fromCoord_eq_one hp hq.bb, norm_fromCoord_eq_one hp hq.cc,
    by rw [act_fst, act_snd_fst, frameVec, frameVec, inner_fromCoord hp]; exact hq.ab,
    by rw [act_fst, act_snd_snd, frameVec, frameVec, inner_fromCoord hp]; exact hq.ac,
    by rw [act_snd_fst, act_snd_snd, frameVec, frameVec, inner_fromCoord hp]; exact hq.bc⟩

theorem measurableSet_frames : MeasurableSet {p : E3 × E3 × E3 | IsFrame p.1 p.2.1 p.2.2} := by
  have e : {p : E3 × E3 × E3 | IsFrame p.1 p.2.1 p.2.2} =
      {p | ‖p.1‖ = 1} ∩ {p | ‖p.2.1‖ = 1} ∩ {p | ‖p.2.2‖ = 1} ∩ {p | ⟪p.1, p.2.1⟫_ℝ = 0} ∩
        {p | ⟪p.1, p.2.2⟫_ℝ = 0} ∩ {p | ⟪p.2.1, p.2.2⟫_ℝ = 0} := by
    ext p
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.normA, h.normB⟩, h.normN⟩, h.AB⟩, h.An⟩, h.Bn⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [e]
  refine IsClosed.measurableSet ?_
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
    ?_) ?_) ?_
  all_goals exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The linear map with matrix the triple `p`. -/
noncomputable def frameLin (p : E3 × E3 × E3) : E3 →ₗ[ℝ] E3 where
  toFun x := frameVec p (coords x)
  map_add' x y := by
    simp only [frameVec, fromCoord, coords, PiLp.add_apply]; module
  map_smul' k x := by
    simp only [frameVec, fromCoord, coords, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

/-- The linear isometry with matrix the frame `p`. -/
noncomputable def frameIso (p : E3 × E3 × E3) (hp : IsFrame p.1 p.2.1 p.2.2) : E3 ≃ₗᵢ[ℝ] E3 :=
  ((frameLin p).isometryOfInner fun x y => by
    show ⟪fromCoord p.1 p.2.1 p.2.2 (coords x), fromCoord p.1 p.2.1 p.2.2 (coords y)⟫_ℝ = ⟪x, y⟫_ℝ
    rw [inner_fromCoord hp, inner_eq_dot_coords]).toLinearIsometryEquiv rfl

theorem frameIso_apply (p : E3 × E3 × E3) (hp : IsFrame p.1 p.2.1 p.2.2) (x : E3) :
    frameIso p hp x = frameVec p (coords x) := rfl

/-! ### Invariance -/

variable {ρ : Measure (E3 × E3 × E3)}

theorem IsHaarFrame.map_tmul_left (hρ : IsHaarFrame ρ) {g : E3 × E3 × E3}
    (hg : IsFrame g.1 g.2.1 g.2.2) : ρ.map (fun h => tmul g h) = ρ := by
  have h := hρ.map_eq (frameIso g hg)
  have e : (fun p : E3 × E3 × E3 =>
      (frameIso g hg p.1, frameIso g hg p.2.1, frameIso g hg p.2.2)) = fun h => tmul g h := by
    funext p; rfl
  rwa [e] at h

/-- The law of a Haar-random frame is invariant under transposition (inversion). -/
theorem IsHaarFrame.map_transp (hρ : IsHaarFrame ρ) : ρ.map transp = ρ := by
  have := hρ.isProbabilityMeasure
  have mt : Measurable transp := continuous_transp.measurable
  set ρ' := ρ.map transp with hρ'
  have : IsProbabilityMeasure ρ' := (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).mpr ‹_›
  -- `ρ'` is right invariant
  have hright : ∀ h : E3 × E3 × E3, IsFrame h.1 h.2.1 h.2.2 →
      ρ'.map (fun g => tmul g h) = ρ' := by
    intro h hh
    have e : (fun g => tmul g h) ∘ transp = transp ∘ fun p => tmul (transp h) p := by
      funext p
      simp only [Function.comp_apply, transp_tmul, transp_transp]
    rw [hρ', Measure.map_map (measurable_tmul_right h) mt, e,
      ← Measure.map_map mt (measurable_tmul_left _), hρ.map_tmul_left (isFrame_transp hh)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hsw : Measurable fun x : (E3 × E3 × E3) × (E3 × E3 × E3) => tmul x.2 x.1 :=
    Measurable.comp (g := fun x : (E3 × E3 × E3) × (E3 × E3 × E3) => tmul x.1 x.2)
      (f := Prod.swap) continuous_tmul.measurable measurable_swap
  have hmeas : Measurable fun x : (E3 × E3 × E3) × (E3 × E3 × E3) => f (tmul x.2 x.1) :=
    Measurable.comp (g := f) (f := fun x : (E3 × E3 × E3) × (E3 × E3 × E3) => tmul x.2 x.1)
      hf hsw
  calc ∫⁻ x, f x ∂ρ' = ∫⁻ _h, ∫⁻ x, f x ∂ρ' ∂ρ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ h, ∫⁻ g, f (tmul g h) ∂ρ' ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hρ.isFrame] with h hh
        conv_lhs => rw [← hright h hh]
        rw [lintegral_map hf (measurable_tmul_right h)]
    _ = ∫⁻ g, ∫⁻ h, f (tmul g h) ∂ρ ∂ρ' :=
        lintegral_lintegral_swap (f := fun h g => f (tmul g h)) hmeas.aemeasurable
    _ = ∫⁻ _g, ∫⁻ x, f x ∂ρ ∂ρ' := by
        have hfr' : ∀ᵐ g ∂ρ', IsFrame g.1 g.2.1 g.2.2 := by
          rw [hρ', ae_map_iff mt.aemeasurable measurableSet_frames]
          filter_upwards [hρ.isFrame] with p hp using isFrame_transp hp
        refine lintegral_congr_ae ?_
        filter_upwards [hfr'] with g hg
        conv_rhs => rw [← hρ.map_tmul_left hg]
        rw [lintegral_map hf (measurable_tmul_left g)]
    _ = ∫⁻ x, f x ∂ρ := by
        rw [lintegral_const, measure_univ, mul_one]

theorem IsHaarFrame.map_tmul_right (hρ : IsHaarFrame ρ) {h : E3 × E3 × E3}
    (hh : IsFrame h.1 h.2.1 h.2.2) : ρ.map (fun g => tmul g h) = ρ := by
  have mt : Measurable transp := continuous_transp.measurable
  have e : (fun g => tmul g h) ∘ transp = transp ∘ fun p => tmul (transp h) p := by
    funext p
    simp only [Function.comp_apply, transp_tmul, transp_transp]
  calc ρ.map (fun g => tmul g h) = (ρ.map transp).map (fun g => tmul g h) := by
        rw [hρ.map_transp]
    _ = ρ := by
        rw [Measure.map_map (measurable_tmul_right h) mt, e,
          ← Measure.map_map mt (measurable_tmul_left _), hρ.map_tmul_left (isFrame_transp hh),
          hρ.map_transp]

/-- **Right invariance.**  The law of a Haar-random frame `p` is invariant under
`p ↦ (p a, p b, p c)` for every orthonormal triple of coordinate vectors `(a, b, c)`. -/
theorem IsHaarFrame.map_act (hρ : IsHaarFrame ρ) {a b c : Coord} (hq : IsCoordFrame a b c) :
    ρ.map (fun p => act p a b c) = ρ :=
  hρ.map_tmul_right (h := (ofCoords a, ofCoords b, ofCoords c)) hq.isFrame

theorem IsHaarFrame.integral_act (hρ : IsHaarFrame ρ) {a b c : Coord} (hq : IsCoordFrame a b c)
    {G : E3 × E3 × E3 → ℝ} (hG : Measurable G) :
    ∫ p, G (act p a b c) ∂ρ = ∫ p, G p ∂ρ := by
  conv_rhs => rw [← hρ.map_act hq]
  rw [integral_map (measurable_act a b c).aemeasurable hG.aestronglyMeasurable]

end UnitSquare
