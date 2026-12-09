module

public import UnitSquare.Lemma7
public import UnitSquare.OAI.PlaneSpectrum.Basic

/-!
# The dual group of `K³`

`G3` is `K³` (`algPts`) with the discrete topology, `D3` its compact dual.  This file sets up

* the coordinate planes `(1,2)` and `(1,3)` as copies of `E = K(i)` inside `K³`, and the second
  axis as a copy of `F = K` (`hom12`, `hom13`, `hom2`), with the restriction maps of characters
  `res12`, `res13`, `res2`;
* the rotations of `K³` in the planes `(1,2)` and `(1,3)` by elements of the algebraic circle
  group `K`, and their dual actions `act12`, `act13` on `D3`;
* the continuous characters `j3 ξ`, `ξ ∈ ℝ³`, and the fact that a character which is continuous
  on the plane `(1,3)` and on the second axis is of this form.

Notation of the reference development (`OAI.PlaneFiveColor.Spectral`): `E` is the field of
algebraic complex numbers, `F` the field of real algebraic numbers, `D` the dual of `E` with
the discrete topology, `C ⊆ D` the continuous characters, `K` the group of algebraic complex
numbers of modulus one acting on `D`.
-/

@[expose] public section

open OAI OAI.PlaneFiveColor.Spectral
open scoped InnerProductSpace

namespace UnitSquare

noncomputable section

/-! ### Points of `K³` -/

/-- The point `(a, b, c)` of `K³`. -/
def mkPt (a b c : F) : algPts :=
  ⟨!₂[(a : ℝ), (b : ℝ), (c : ℝ)], by
    intro i
    fin_cases i
    · exact mem_algebraicClosure_iff.mp a.2
    · exact mem_algebraicClosure_iff.mp b.2
    · exact mem_algebraicClosure_iff.mp c.2⟩

@[simp] theorem mkPt_zero (a b c : F) : (mkPt a b c : E3) 0 = a := rfl
@[simp] theorem mkPt_one (a b c : F) : (mkPt a b c : E3) 1 = b := rfl
@[simp] theorem mkPt_two (a b c : F) : (mkPt a b c : E3) 2 = c := rfl

theorem algPts_ext {p q : algPts} (h0 : (p : E3) 0 = (q : E3) 0) (h1 : (p : E3) 1 = (q : E3) 1)
    (h2 : (p : E3) 2 = (q : E3) 2) : p = q :=
  Subtype.ext (E3_ext h0 h1 h2)

/-- The `i`-th coordinate of a point of `K³`, as a real algebraic number. -/
def coordF (p : algPts) (i : Fin 3) : F := ⟨(p : E3) i, mem_algebraicClosure_iff.mpr (p.2 i)⟩

@[simp] theorem coe_coordF (p : algPts) (i : Fin 3) : (coordF p i : ℝ) = (p : E3) i := rfl

theorem mkPt_coordF (p : algPts) : mkPt (coordF p 0) (coordF p 1) (coordF p 2) = p :=
  algPts_ext rfl rfl rfl

theorem mkPt_add (a b c a' b' c' : F) :
    mkPt (a + a') (b + b') (c + c') = mkPt a b c + mkPt a' b' c' :=
  algPts_ext rfl rfl rfl

@[simp] theorem mkPt_zero_zero_zero : mkPt 0 0 0 = 0 := algPts_ext rfl rfl rfl

instance countable_algPts : Countable algPts := by
  have hF : Countable F := by
    apply Set.Countable.to_subtype
    have heq : (algebraicClosure ℚ ℝ : Set ℝ) = {x | IsAlgebraic ℚ x} := by
      ext z
      exact mem_algebraicClosure_iff
    rw [heq]
    exact Algebraic.countable ℚ ℝ
  have hinj : Function.Injective (fun p : algPts => fun i : Fin 3 => coordF p i) := by
    intro p q h
    exact algPts_ext (congrArg Subtype.val (congrFun h 0)) (congrArg Subtype.val (congrFun h 1))
      (congrArg Subtype.val (congrFun h 2))
  exact hinj.countable

/-! ### The discrete group and its dual -/

/-- `K³` with the discrete topology, written multiplicatively. -/
def G3 := Multiplicative algPts deriving CommGroup

instance : TopologicalSpace G3 := ⊥
instance : DiscreteTopology G3 := ⟨rfl⟩
instance : IsTopologicalGroup G3 := inferInstance
instance : Countable G3 := inferInstanceAs (Countable algPts)

/-- The compact dual group of `K³`. -/
abbrev D3 := PontryaginDual G3

instance : SecondCountableTopology D3 :=
  ContinuousMonoidHom.isClosedEmbedding_coe.isEmbedding.secondCountableTopology

instance : MeasurableSpace D3 := borel D3
instance : BorelSpace D3 := ⟨rfl⟩

/-- The element of `G3` given by a point of `K³`. -/
def gp (p : algPts) : G3 := Multiplicative.ofAdd p

@[simp] theorem gp_add (p q : algPts) : gp (p + q) = gp p * gp q := rfl
@[simp] theorem gp_zero : gp 0 = 1 := rfl

/-- Evaluation of a character at a point of `K³`. -/
def ev3 (p : algPts) (χ : D3) : Circle := χ (gp p)

theorem ev3_add (p q : algPts) (χ : D3) : ev3 (p + q) χ = ev3 p χ * ev3 q χ := map_mul χ _ _

theorem continuous_ev3 (p : algPts) : Continuous (ev3 p) :=
  (continuous_apply (gp p)).comp ContinuousMonoidHom.isClosedEmbedding_coe.continuous

theorem continuous_ev3_coe (p : algPts) : Continuous fun χ : D3 => (ev3 p χ : ℂ) :=
  continuous_subtype_val.comp (continuous_ev3 p)

/-! ### Coordinate planes and axes -/

/-- The plane of the first two coordinates, as a copy of `E`. -/
def hom12 : DiscreteE →ₜ* G3 where
  toFun z := gp (mkPt (reF (Multiplicative.toAdd z)) (imF (Multiplicative.toAdd z)) 0)
  map_one' := by
    change gp (mkPt (reF 0) (imF 0) 0) = 1
    rw [← gp_zero]
    exact congrArg gp (algPts_ext (by simp) (by simp) rfl)
  map_mul' z w := by
    change gp (mkPt (reF (_ + _)) (imF (_ + _)) 0) = gp _ * gp _
    rw [← gp_add]
    exact congrArg gp (algPts_ext (by simp) (by simp) (by simp))
  continuous_toFun := continuous_of_discreteTopology

/-- The plane of the first and third coordinates, as a copy of `E`. -/
def hom13 : DiscreteE →ₜ* G3 where
  toFun z := gp (mkPt (reF (Multiplicative.toAdd z)) 0 (imF (Multiplicative.toAdd z)))
  map_one' := by
    change gp (mkPt (reF 0) 0 (imF 0)) = 1
    rw [← gp_zero]
    exact congrArg gp (algPts_ext (by simp) rfl (by simp))
  map_mul' z w := by
    change gp (mkPt (reF (_ + _)) 0 (imF (_ + _))) = gp _ * gp _
    rw [← gp_add]
    exact congrArg gp (algPts_ext (by simp) (by simp) (by simp))
  continuous_toFun := continuous_of_discreteTopology

/-- The second axis, as a copy of `F`. -/
def hom2 : DiscreteF →ₜ* G3 where
  toFun t := gp (mkPt 0 (Multiplicative.toAdd t) 0)
  map_one' := by
    change gp (mkPt 0 0 0) = 1
    rw [mkPt_zero_zero_zero]
    rfl
  map_mul' t s := by
    change gp (mkPt 0 (_ + _) 0) = gp _ * gp _
    rw [← gp_add]
    exact congrArg gp (algPts_ext (by simp) (by simp) (by simp))
  continuous_toFun := continuous_of_discreteTopology

/-- Restriction of a character of `K³` to the plane of the first two coordinates. -/
def res12 (χ : D3) : D := χ.comp hom12

/-- Restriction of a character of `K³` to the plane of the first and third coordinates. -/
def res13 (χ : D3) : D := χ.comp hom13

/-- Restriction of a character of `K³` to the second axis. -/
def res2 (χ : D3) : DF := χ.comp hom2

theorem continuous_res12 : Continuous res12 := hom12.continuous_comp_left
theorem continuous_res13 : Continuous res13 := hom13.continuous_comp_left
theorem continuous_res2 : Continuous res2 := hom2.continuous_comp_left

/-- The complex algebraic number `a + i b`. -/
def cplx (a b : F) : E := ofF a + imagUnit * ofF b

@[simp] theorem reF_cplx (a b : F) : reF (cplx a b) = a := by
  apply Subtype.ext
  simp [cplx]

@[simp] theorem imF_cplx (a b : F) : imF (cplx a b) = b := by
  apply Subtype.ext
  simp [cplx]

theorem coe_cplx (a b : F) : ((cplx a b : E) : ℂ) = ((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ) := rfl

theorem inner_coe_cplx (w : ℂ) (a b : F) :
    inner ℝ w ((cplx a b : E) : ℂ) = w.re * (a : ℝ) + w.im * (b : ℝ) := by
  rw [coe_cplx, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

theorem cplx_ne_zero {a b : F} (h : a ≠ 0 ∨ b ≠ 0) : cplx a b ≠ 0 := by
  intro h0
  have h1 : reF (cplx a b) = 0 := by rw [h0]; apply Subtype.ext; simp
  have h2 : imF (cplx a b) = 0 := by rw [h0]; apply Subtype.ext; simp
  rw [reF_cplx] at h1
  rw [imF_cplx] at h2
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem res12_apply (χ : D3) (a b : F) :
    res12 χ (Multiplicative.ofAdd (cplx a b)) = ev3 (mkPt a b 0) χ := by
  change χ (gp (mkPt (reF (cplx a b)) (imF (cplx a b)) 0)) = _
  rw [reF_cplx, imF_cplx]
  rfl

theorem res13_apply (χ : D3) (a b : F) :
    res13 χ (Multiplicative.ofAdd (cplx a b)) = ev3 (mkPt a 0 b) χ := by
  change χ (gp (mkPt (reF (cplx a b)) 0 (imF (cplx a b)))) = _
  rw [reF_cplx, imF_cplx]
  rfl

theorem res2_apply (χ : D3) (t : F) : res2 χ (Multiplicative.ofAdd t) = ev3 (mkPt 0 t 0) χ := rfl

/-- A character splits along the plane `(1,2)` and the third axis. -/
theorem ev3_split12 (p : algPts) (χ : D3) :
    ev3 p χ = res12 χ (Multiplicative.ofAdd (cplx (coordF p 0) (coordF p 1))) *
      ev3 (mkPt 0 0 (coordF p 2)) χ := by
  rw [res12_apply, ← ev3_add]
  congr 1
  exact algPts_ext (by simp) (by simp) (by simp)

/-- A character splits along the plane `(1,3)` and the second axis. -/
theorem ev3_split13 (p : algPts) (χ : D3) :
    ev3 p χ = res13 χ (Multiplicative.ofAdd (cplx (coordF p 0) (coordF p 2))) *
      ev3 (mkPt 0 (coordF p 1) 0) χ := by
  rw [res13_apply, ← ev3_add]
  congr 1
  exact algPts_ext (by simp) (by simp) (by simp)

/-! ### Rotations -/

/-- The cosine of an algebraic rotation. -/
def cosK (u : K) : F := reF (kCoeff u)

/-- The sine of an algebraic rotation. -/
def sinK (u : K) : F := imF (kCoeff u)

theorem cosK_sq_add_sinK_sq (u : K) : ((cosK u : F) : ℝ) ^ 2 + ((sinK u : F) : ℝ) ^ 2 = 1 := by
  have h : ‖(u.val : ℂ)‖ = 1 := Circle.norm_coe _
  have h2 : Complex.normSq (u.val : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h, one_pow]
  rw [Complex.normSq_apply] at h2
  change (u.val : ℂ).re ^ 2 + (u.val : ℂ).im ^ 2 = 1
  nlinarith [h2]

/-- Rotation of `K³` in the plane of the first two coordinates. -/
def rotPt12 (u : K) (p : algPts) : algPts :=
  mkPt (cosK u * coordF p 0 - sinK u * coordF p 1) (sinK u * coordF p 0 + cosK u * coordF p 1)
    (coordF p 2)

/-- Rotation of `K³` in the plane of the first and third coordinates. -/
def rotPt13 (u : K) (p : algPts) : algPts :=
  mkPt (cosK u * coordF p 0 - sinK u * coordF p 2) (coordF p 1)
    (sinK u * coordF p 0 + cosK u * coordF p 2)

theorem coe_rotPt12 (u : K) (p : algPts) :
    (rotPt12 u p : E3) = rotZ (cosK u) (sinK u) p := E3_ext rfl rfl rfl

theorem rotPt12_add (u : K) (p q : algPts) : rotPt12 u (p + q) = rotPt12 u p + rotPt12 u q := by
  apply algPts_ext
  · change (cosK u : ℝ) * ((p : E3) 0 + (q : E3) 0) - (sinK u : ℝ) * ((p : E3) 1 + (q : E3) 1) =
      ((cosK u : ℝ) * (p : E3) 0 - (sinK u : ℝ) * (p : E3) 1) +
        ((cosK u : ℝ) * (q : E3) 0 - (sinK u : ℝ) * (q : E3) 1)
    ring
  · change (sinK u : ℝ) * ((p : E3) 0 + (q : E3) 0) + (cosK u : ℝ) * ((p : E3) 1 + (q : E3) 1) =
      ((sinK u : ℝ) * (p : E3) 0 + (cosK u : ℝ) * (p : E3) 1) +
        ((sinK u : ℝ) * (q : E3) 0 + (cosK u : ℝ) * (q : E3) 1)
    ring
  · rfl

theorem rotPt13_add (u : K) (p q : algPts) : rotPt13 u (p + q) = rotPt13 u p + rotPt13 u q := by
  apply algPts_ext
  · change (cosK u : ℝ) * ((p : E3) 0 + (q : E3) 0) - (sinK u : ℝ) * ((p : E3) 2 + (q : E3) 2) =
      ((cosK u : ℝ) * (p : E3) 0 - (sinK u : ℝ) * (p : E3) 2) +
        ((cosK u : ℝ) * (q : E3) 0 - (sinK u : ℝ) * (q : E3) 2)
    ring
  · rfl
  · change (sinK u : ℝ) * ((p : E3) 0 + (q : E3) 0) + (cosK u : ℝ) * ((p : E3) 2 + (q : E3) 2) =
      ((sinK u : ℝ) * (p : E3) 0 + (cosK u : ℝ) * (p : E3) 2) +
        ((sinK u : ℝ) * (q : E3) 0 + (cosK u : ℝ) * (q : E3) 2)
    ring

theorem rotPt12_zero (u : K) : rotPt12 u 0 = 0 := by
  apply algPts_ext <;> simp [rotPt12, coordF]

theorem rotPt13_zero (u : K) : rotPt13 u 0 = 0 := by
  apply algPts_ext <;> simp [rotPt13, coordF]

/-- Rotation in the plane `(1,2)` as an endomorphism of the discrete group. -/
def rotHom12 (u : K) : G3 →ₜ* G3 where
  toFun g := gp (rotPt12 u (Multiplicative.toAdd g))
  map_one' := congrArg gp (rotPt12_zero u)
  map_mul' _ _ := congrArg gp (rotPt12_add u _ _)
  continuous_toFun := continuous_of_discreteTopology

/-- Rotation in the plane `(1,3)` as an endomorphism of the discrete group. -/
def rotHom13 (u : K) : G3 →ₜ* G3 where
  toFun g := gp (rotPt13 u (Multiplicative.toAdd g))
  map_one' := congrArg gp (rotPt13_zero u)
  map_mul' _ _ := congrArg gp (rotPt13_add u _ _)
  continuous_toFun := continuous_of_discreteTopology

/-- The dual action of the rotations in the plane `(1,2)`. -/
def act12 (u : K) (χ : D3) : D3 := χ.comp (rotHom12 u)

/-- The dual action of the rotations in the plane `(1,3)`. -/
def act13 (u : K) (χ : D3) : D3 := χ.comp (rotHom13 u)

theorem continuous_act12 (u : K) : Continuous (act12 u) := (rotHom12 u).continuous_comp_left
theorem continuous_act13 (u : K) : Continuous (act13 u) := (rotHom13 u).continuous_comp_left

theorem ev3_act12 (u : K) (p : algPts) (χ : D3) : ev3 p (act12 u χ) = ev3 (rotPt12 u p) χ := rfl
theorem ev3_act13 (u : K) (p : algPts) (χ : D3) : ev3 p (act13 u χ) = ev3 (rotPt13 u p) χ := rfl

theorem coe_kCoeff_mul (u : K) (z : E) :
    ((kCoeff u * z : E) : ℂ) = (u.val : ℂ) * (z : ℂ) := rfl

/-- Restriction to the plane `(1,2)` intertwines the two rotation actions. -/
theorem res12_act12 (u : K) (χ : D3) : res12 (act12 u χ) = u • res12 χ := by
  apply PontryaginDual.ext
  intro z
  change χ (gp (rotPt12 u (mkPt (reF (Multiplicative.toAdd z)) (imF (Multiplicative.toAdd z)) 0))) =
    χ (gp (mkPt (reF (kCoeff u * Multiplicative.toAdd z))
      (imF (kCoeff u * Multiplicative.toAdd z)) 0))
  congr 2
  apply algPts_ext
  · change (cosK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).re -
      (sinK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).im = ((u.val : ℂ) * ((Multiplicative.toAdd z : E) : ℂ)).re
    rw [Complex.mul_re]
    rfl
  · change (sinK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).re +
      (cosK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).im = ((u.val : ℂ) * ((Multiplicative.toAdd z : E) : ℂ)).im
    rw [Complex.mul_im]
    change (u.val : ℂ).im * _ + (u.val : ℂ).re * _ = _
    ring
  · rfl

/-- Restriction to the plane `(1,3)` intertwines the two rotation actions. -/
theorem res13_act13 (u : K) (χ : D3) : res13 (act13 u χ) = u • res13 χ := by
  apply PontryaginDual.ext
  intro z
  change χ (gp (rotPt13 u (mkPt (reF (Multiplicative.toAdd z)) 0 (imF (Multiplicative.toAdd z))))) =
    χ (gp (mkPt (reF (kCoeff u * Multiplicative.toAdd z)) 0
      (imF (kCoeff u * Multiplicative.toAdd z))))
  congr 2
  apply algPts_ext
  · change (cosK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).re -
      (sinK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).im = ((u.val : ℂ) * ((Multiplicative.toAdd z : E) : ℂ)).re
    rw [Complex.mul_re]
    rfl
  · rfl
  · change (sinK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).re +
      (cosK u : ℝ) * ((Multiplicative.toAdd z : E) : ℂ).im = ((u.val : ℂ) * ((Multiplicative.toAdd z : E) : ℂ)).im
    rw [Complex.mul_im]
    change (u.val : ℂ).im * _ + (u.val : ℂ).re * _ = _
    ring

/-- The rotations in the plane `(1,3)` fix the second axis. -/
theorem res2_act13 (u : K) (χ : D3) : res2 (act13 u χ) = res2 χ := by
  apply PontryaginDual.ext
  intro t
  change χ (gp (rotPt13 u (mkPt 0 (Multiplicative.toAdd t) 0))) =
    χ (gp (mkPt 0 (Multiplicative.toAdd t) 0))
  congr 2
  apply algPts_ext <;> simp [rotPt13, coordF]

theorem rotPt12_axis3 (u : K) (t : F) : rotPt12 u (mkPt 0 0 t) = mkPt 0 0 t := by
  apply algPts_ext <;> simp [rotPt12, coordF]

theorem rotPt13_axis2 (u : K) (t : F) : rotPt13 u (mkPt 0 t 0) = mkPt 0 t 0 := by
  apply algPts_ext <;> simp [rotPt13, coordF]

/-- Composition of rotations in the plane `(1,3)`. -/
theorem rotPt13_mul (u w : K) (p : algPts) : rotPt13 (u * w) p = rotPt13 u (rotPt13 w p) := by
  have hc : ((cosK (u * w) : F) : ℝ) = (cosK u : ℝ) * (cosK w : ℝ) - (sinK u : ℝ) * (sinK w : ℝ) := by
    change ((u.val : ℂ) * (w.val : ℂ)).re = _
    rw [Complex.mul_re]
    rfl
  have hs : ((sinK (u * w) : F) : ℝ) = (cosK u : ℝ) * (sinK w : ℝ) + (sinK u : ℝ) * (cosK w : ℝ) := by
    change ((u.val : ℂ) * (w.val : ℂ)).im = _
    rw [Complex.mul_im]
    rfl
  apply algPts_ext
  · change ((cosK (u * w) : F) : ℝ) * (p : E3) 0 - ((sinK (u * w) : F) : ℝ) * (p : E3) 2 =
      (cosK u : ℝ) * ((cosK w : ℝ) * (p : E3) 0 - (sinK w : ℝ) * (p : E3) 2) -
        (sinK u : ℝ) * ((sinK w : ℝ) * (p : E3) 0 + (cosK w : ℝ) * (p : E3) 2)
    rw [hc, hs]
    ring
  · rfl
  · change ((sinK (u * w) : F) : ℝ) * (p : E3) 0 + ((cosK (u * w) : F) : ℝ) * (p : E3) 2 =
      (sinK u : ℝ) * ((cosK w : ℝ) * (p : E3) 0 - (sinK w : ℝ) * (p : E3) 2) +
        (cosK u : ℝ) * ((sinK w : ℝ) * (p : E3) 0 + (cosK w : ℝ) * (p : E3) 2)
    rw [hc, hs]
    ring

theorem act13_mul (u w : K) (χ : D3) : act13 (u * w) χ = act13 w (act13 u χ) := by
  apply PontryaginDual.ext
  intro g
  change χ (gp (rotPt13 (u * w) (Multiplicative.toAdd g))) =
    χ (gp (rotPt13 u (rotPt13 w (Multiplicative.toAdd g))))
  rw [rotPt13_mul]

/-! ### Continuous characters -/

/-- The characters continuous on the plane `(1,2)`. -/
def A12 : Set D3 := res12 ⁻¹' (C : Set D)

/-- The characters continuous on the plane `(1,3)`. -/
def A13 : Set D3 := res13 ⁻¹' (C : Set D)

/-- The characters continuous on the second axis. -/
def A2 : Set D3 := res2 ⁻¹' CF

theorem measurableSet_A12 : MeasurableSet A12 := measurableSet_C.preimage continuous_res12.measurable
theorem measurableSet_A13 : MeasurableSet A13 := measurableSet_C.preimage continuous_res13.measurable
theorem measurableSet_A2 : MeasurableSet A2 := measurableSet_CF.preimage continuous_res2.measurable

theorem act12_mem_A12 (u : K) (χ : D3) : act12 u χ ∈ A12 ↔ χ ∈ A12 := by
  change res12 (act12 u χ) ∈ (C : Set D) ↔ res12 χ ∈ (C : Set D)
  rw [res12_act12]
  exact scalar_mem_C_iff (a := kCoeff u) (fun h => by
    have h1 : ‖(u.val : ℂ)‖ = 1 := Circle.norm_coe _
    have h2 : (u.val : ℂ) = 0 := congrArg Subtype.val h
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1) (res12 χ)

theorem act13_mem_A13 (u : K) (χ : D3) : act13 u χ ∈ A13 ↔ χ ∈ A13 := by
  change res13 (act13 u χ) ∈ (C : Set D) ↔ res13 χ ∈ (C : Set D)
  rw [res13_act13]
  exact scalar_mem_C_iff (a := kCoeff u) (fun h => by
    have h1 : ‖(u.val : ℂ)‖ = 1 := Circle.norm_coe _
    have h2 : (u.val : ℂ) = 0 := congrArg Subtype.val h
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1) (res13 χ)

/-- A character continuous on the plane `(1,2)` is continuous on the second axis. -/
theorem A12_subset_A2 : A12 ⊆ A2 := by
  rintro χ ⟨ζ, hζ⟩
  refine ⟨(Multiplicative.toAdd ζ : ℂ).im, ?_⟩
  apply PontryaginDual.ext
  intro t
  have h := congrArg (fun d : D => d (Multiplicative.ofAdd (cplx 0 (Multiplicative.toAdd t)))) hζ
  change j (Multiplicative.toAdd ζ) (Multiplicative.ofAdd (cplx 0 (Multiplicative.toAdd t))) =
    res12 χ (Multiplicative.ofAdd (cplx 0 (Multiplicative.toAdd t))) at h
  rw [res12_apply] at h
  change _ = ev3 (mkPt 0 (Multiplicative.toAdd t) 0) χ
  rw [← h]
  change Circle.exp ((Multiplicative.toAdd ζ : ℂ).im * ((Multiplicative.toAdd t : F) : ℝ)) =
    Circle.exp (inner ℝ (Multiplicative.toAdd ζ : ℂ) ((cplx 0 (Multiplicative.toAdd t) : E) : ℂ))
  rw [inner_coe_cplx]
  simp

/-- The continuous character of `K³` with frequency `ξ ∈ ℝ³`. -/
def j3 (ξ : E3) : D3 where
  toFun g := Circle.exp ⟪ξ, ((Multiplicative.toAdd g : algPts) : E3)⟫_ℝ
  map_one' := by
    change Circle.exp ⟪ξ, ((0 : algPts) : E3)⟫_ℝ = 1
    simp
  map_mul' g h := by
    change Circle.exp ⟪ξ, ((Multiplicative.toAdd g + Multiplicative.toAdd h : algPts) : E3)⟫_ℝ = _
    rw [AddSubgroup.coe_add, inner_add_right, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

theorem ev3_j3 (ξ : E3) (p : algPts) : ev3 p (j3 ξ) = Circle.exp ⟪ξ, (p : E3)⟫_ℝ := rfl

theorem continuous_j3 : Continuous j3 := by
  apply ContinuousMonoidHom.isClosedEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro g
  exact Circle.exp.continuous.comp (continuous_id.inner continuous_const)

theorem j3_injective : Function.Injective j3 := by
  intro ξ η h
  have key : ∀ i : Fin 3, ξ i = η i := by
    intro i
    have hz : ξ i - η i = 0 := by
      refine frequency_zero_of_rational_tests (ξ i - η i) fun q => ?_
      -- test at the point `q eᵢ`
      let c : Fin 3 → F := fun k => if k = i then ((q : ℚ) : F) else 0
      have h1 := congrArg (ev3 (mkPt (c 0) (c 1) (c 2))) h
      rw [ev3_j3, ev3_j3] at h1
      have e1 : ∀ ζ : E3, ⟪ζ, (mkPt (c 0) (c 1) (c 2) : E3)⟫_ℝ = ζ i * (q : ℝ) := by
        intro ζ
        rw [inner_E3]
        fin_cases i <;> simp [c]
      rw [e1, e1] at h1
      have h2 : Circle.exp ((ξ i - η i) * (q : ℝ)) =
          Circle.exp (ξ i * (q : ℝ)) / Circle.exp (η i * (q : ℝ)) := by
        rw [sub_mul, Circle.exp_sub]
      rw [h2, h1, div_self']
    linarith
  exact E3_ext (key 0) (key 1) (key 2)

/-- A character continuous on the plane `(1,3)` and on the second axis is a continuous
character of `K³`. -/
theorem mem_range_j3 {χ : D3} (h13 : χ ∈ A13) (h2 : χ ∈ A2) : χ ∈ Set.range j3 := by
  obtain ⟨ζ, hζ⟩ := h13
  obtain ⟨l, hl⟩ := h2
  refine ⟨!₂[(Multiplicative.toAdd ζ : ℂ).re, l, (Multiplicative.toAdd ζ : ℂ).im], ?_⟩
  apply PontryaginDual.ext
  intro g
  obtain ⟨p, rfl⟩ : ∃ p : algPts, gp p = g := ⟨Multiplicative.toAdd g, rfl⟩
  change ev3 p (j3 _) = ev3 p χ
  rw [ev3_split13 p χ, ev3_j3]
  have h1 := congrArg
    (fun d : D => d (Multiplicative.ofAdd (cplx (coordF p 0) (coordF p 2)))) hζ
  change j (Multiplicative.toAdd ζ) (Multiplicative.ofAdd (cplx (coordF p 0) (coordF p 2))) =
    res13 χ (Multiplicative.ofAdd (cplx (coordF p 0) (coordF p 2))) at h1
  have h2' := congrArg (fun d : DF => d (Multiplicative.ofAdd (coordF p 1))) hl
  change jF l (Multiplicative.ofAdd (coordF p 1)) = res2 χ (Multiplicative.ofAdd (coordF p 1)) at h2'
  rw [res2_apply] at h2'
  rw [← h1, ← h2']
  change Circle.exp ⟪!₂[(Multiplicative.toAdd ζ : ℂ).re, l, (Multiplicative.toAdd ζ : ℂ).im],
      (p : E3)⟫_ℝ =
    Circle.exp (inner ℝ (Multiplicative.toAdd ζ : ℂ) ((cplx (coordF p 0) (coordF p 2) : E) : ℂ)) *
      Circle.exp (l * ((coordF p 1 : F) : ℝ))
  rw [← Circle.exp_add, inner_coe_cplx, inner_E3]
  congr 1
  change (Multiplicative.toAdd ζ : ℂ).re * (p : E3) 0 + l * (p : E3) 1 +
      (Multiplicative.toAdd ζ : ℂ).im * (p : E3) 2 =
    (Multiplicative.toAdd ζ : ℂ).re * (p : E3) 0 + (Multiplicative.toAdd ζ : ℂ).im * (p : E3) 2 +
      l * (p : E3) 1
  ring

end

end UnitSquare
