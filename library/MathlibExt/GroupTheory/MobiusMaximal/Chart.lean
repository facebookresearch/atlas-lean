/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The circle cut at one

The real Cayley coordinate increases with the angle. Even a possibly discontinuous strictly
increasing lift of a homeomorphism fixing one forces the homeomorphism to increase in this
coordinate: a decreasing map would give a strictly increasing integer turn count on the line.
-/

open Set Real
open scoped ComplexConjugate

noncomputable section

namespace MobiusMaximal

/-- The angle in `(-π, π)` of the negative of the point with coordinate `x`. -/
@[expose] public def angle (x : ℝ) : ℝ := 2 * arctan x

/-- The inverse Cayley coordinate, with the point `1` omitted. -/
@[expose] public def point (x : ℝ) : Circle := -Circle.exp (angle x)

/-- The Cayley coordinate on the circle away from `1`. -/
@[expose] public def coord (z : Circle) : ℝ := tan ((-(z : ℂ)).arg / 2)

/-- The angular parameter lies in `(-π, π)`, a scaled corollary of Mathlib's
`Real.arctan_mem_Ioo`. -/
public theorem angle_mem (x : ℝ) : angle x ∈ Ioo (-π) π := by
  have h : (0 : ℝ) < 2 := two_pos
  simpa only [angle, mem_Ioo, ← neg_div, div_lt_iff₀' h, lt_div_iff₀' h] using
    Real.arctan_mem_Ioo x

/-- The angular parameter is strictly increasing, a scaled corollary of Mathlib's
`Real.arctan_strictMono`. -/
public theorem angle_strictMono : StrictMono angle :=
  Real.arctan_strictMono.const_mul two_pos

private theorem continuous_point : Continuous point := by unfold point angle; fun_prop

/-- No finite coordinate represents the pole. -/
public theorem point_ne_one (x : ℝ) : point x ≠ 1 := by
  intro h
  have he : Circle.exp (angle x) = -1 := by rw [← h]; simp [point]
  have hx := angle_mem x
  apply hx.2.ne
  rw [← Circle.arg_exp hx.1 hx.2.le, he, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one]

/-- The coordinate recovers the parameter on the whole real line. -/
@[simp] public theorem coord_point (x : ℝ) : coord (point x) = x := by
  have hx := angle_mem x
  rw [coord, point, Circle.coe_neg, neg_neg, Circle.arg_exp hx.1 hx.2.le, angle,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), tan_arctan]

private theorem arg_mem {z : Circle} (hz : z ≠ 1) : (-(z : ℂ)).arg ∈ Ioo (-π) π := by
  refine ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun he => hz ?_⟩
  apply neg_injective
  apply Circle.injective_arg
  simp only [Circle.coe_neg, Circle.coe_one, he, Complex.arg_neg_one]

/-- Away from the pole the coordinate gives the principal argument of the antipode. -/
public theorem angle_coord {z : Circle} (hz : z ≠ 1) : angle (coord z) = (-(z : ℂ)).arg := by
  obtain ⟨hl, hu⟩ := arg_mem hz
  rw [angle, coord, arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ (by norm_num)]

/-- The inverse coordinate recovers every point other than the pole. -/
public theorem point_coord {z : Circle} (hz : z ≠ 1) : point (coord z) = z := by
  rw [point, angle_coord hz, ← Circle.coe_neg, Circle.exp_arg, neg_neg]

private theorem continuousAt_coord {z : Circle} (hz : z ≠ 1) : ContinuousAt coord z := by
  obtain ⟨hl, hu⟩ := arg_mem hz
  have harg : ContinuousAt (fun z : Circle => (-(z : ℂ)).arg) z :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
      ⟨hu.ne, neg_ne_zero.mpr (Circle.coe_ne_zero z)⟩)).comp
        (f := fun w : Circle => -(w : ℂ)) (by fun_prop)
  have ht : (-(z : ℂ)).arg / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith, by linarith⟩
  exact (continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds ht)).comp
    (f := fun w : Circle => (-(w : ℂ)).arg / 2) (harg.div_const 2)

/-- The angular parametrization agrees with the fractional linear Cayley transform. -/
public theorem coe_point (x : ℝ) : (point x : ℂ) = (x - Complex.I) / (x + Complex.I) := by
  have hx : (x : ℂ) + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have hs : (√(1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(1 + x ^ 2) ≠ 0)
  have hs2 : (√(1 + x ^ 2) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  rw [point, angle, two_mul, Circle.exp_add, Circle.coe_neg, Circle.coe_mul, Circle.coe_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arctan, sin_arctan,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
  field_simp
  linear_combination (Complex.I - x) * hs2 + (-2 * x - Complex.I * x ^ 2 - x ^ 3) *
    Complex.I_sq

/-- A homeomorphism fixing `1` acts on the line in Cayley coordinates. -/
@[expose] public def line (f : Circle ≃ₜ Circle) (x : ℝ) : ℝ := coord (f (point x))

variable {f : Circle ≃ₜ Circle}

/-- The line action intertwines with a circle homeomorphism fixing the pole. -/
public theorem point_line (hf : f 1 = 1) (x : ℝ) : point (line f x) = f (point x) :=
  point_coord (fun h => point_ne_one x (f.injective (h.trans hf.symm)))

/-- A homeomorphism fixing the pole induces a bijection of the line. -/
public theorem line_bijective (hf : f 1 = 1) : Function.Bijective (line f) := by
  constructor
  · intro x y h
    have he := congrArg point h
    rw [point_line hf, point_line hf] at he
    simpa using congrArg coord (f.injective he)
  · intro x
    have hs : f.symm 1 = 1 := f.symm_apply_eq.mpr hf.symm
    exact ⟨line f.symm x, by rw [line, point_line hs, f.apply_symm_apply, coord_point]⟩

/-- A strictly increasing lift, without any regularity assumption on it, implies that the
induced map of the line is strictly increasing. -/
public theorem line_strictMono (hf : f 1 = 1) {F : ℝ → ℝ} (hm : StrictMono F)
    (hl : ∀ t, f (Circle.exp t) = Circle.exp (F t)) : StrictMono (line f) := by
  have hc : Continuous (line f) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (continuousAt_coord (show f (point x) ≠ 1 from fun h =>
      point_ne_one x (f.injective (h.trans hf.symm)))).comp
      (f := f ∘ point) (f.continuous.comp continuous_point).continuousAt
  refine (hc.strictMono_of_inj (line_bijective hf).1).resolve_right fun ha => ?_
  obtain ⟨a, hexp⟩ := Circle.exp_surjective (-1)
  have pe (x : ℝ) : Circle.exp (a + angle x) = point x := by
    rw [Circle.exp_add, hexp, neg_one_mul, point]
  have turns (x : ℝ) := Circle.exp_eq_exp.mp (show
      Circle.exp (F (a + angle x)) = Circle.exp (a + angle (line f x)) by
    rw [← hl, pe, pe, point_line hf])
  choose n hn using turns
  have hs : StrictMono n := by
    intro x y h
    have hF := hm (add_lt_add_right (angle_strictMono h) a)
    rw [hn x, hn y] at hF
    by_contra! h'
    have hh : (n y : ℝ) ≤ n x := by exact_mod_cast h'
    linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2 * π), angle_strictMono (ha h)]
  exact not_countable (Function.Injective.countable hs.injective)

end MobiusMaximal
