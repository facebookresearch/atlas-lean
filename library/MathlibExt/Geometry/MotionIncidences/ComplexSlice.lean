/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.MotionLines
public import MathlibExt.Geometry.MotionIncidences.Along
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FinCases

/-!
# The complex slice at imaginary height

On substituting the imaginary unit for the real height parameter, the
two horizontal coordinates are the sum of two complex numbers and
the imaginary unit times their difference. The first number encodes
the first planar point with its second coordinate negated. The second
number encodes the second point.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The complex coordinate of the first point, reflected across the real axis. -/
@[expose] public noncomputable def first (p : P) : ℂ := ⟨p 0, -p 1⟩

/-- The complex coordinate of the second point. -/
@[expose] public noncomputable def second (q : P) : ℂ := ⟨q 0, q 1⟩

/-- Both complex coordinates determine the respective original point. -/
public theorem coordinates_injective : Function.Injective first ∧ Function.Injective second := by
  constructor
  · intro p q h
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Complex.re h
    · exact neg_injective (congrArg Complex.im h : -p 1 = -q 1)
  · intro p q h
    apply PiLp.ext
    intro i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h

/-- The affine complex vector with height `i` and horizontal coordinates
`z+w` and `i(z-w)`. -/
@[expose] public noncomputable def slice (z w : ℂ) : Fin 4 → ℂ :=
  ![z + w, Complex.I * (z - w), Complex.I, 1]

/-- If a real polynomial `H` agrees on the real axis with the restriction
of `F` to `u + t • v`, evaluating `H` at the imaginary unit gives the value
of `F` at the corresponding complex vector. -/
public theorem eval_imaginary (F : Poly) (u v : V) (H : Polynomial ℝ)
    (h : ∀ t : ℝ, H.eval t = MvPolynomial.eval (u + t • v) F) :
    Polynomial.aeval Complex.I H =
      MvPolynomial.aeval (fun i => (u i : ℂ) + Complex.I * v i) F := by
  let g := fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  have he : H = MvPolynomial.aeval g F := by
    apply Polynomial.funext
    intro t
    rw [h]
    change MvPolynomial.eval _ F = Polynomial.aeval t (MvPolynomial.aeval g F)
    rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
    simp only [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  rw [he, MvPolynomial.comp_aeval_apply]
  simp only [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rfl

private theorem motion_slice (p q : P) :
    (fun i => (intercept p q i : ℂ) + Complex.I * slope p q i) =
      slice (first p) (second q) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [intercept, slope, first, second, slice] <;> ring

/-- A real polynomial vanishing on a motion line vanishes on its
complex slice at height `i`. -/
public theorem slice_zero {F : Poly} {p q : P} (h : Contains F (motion p q)) :
    MvPolynomial.aeval (slice (first p) (second q)) F = 0 := by
  rw [← motion_slice, ← eval_imaginary F _ _ 0, map_zero]
  intro t
  rw [Polynomial.eval_zero]
  exact (h _ ((motion p q).val.add_mem (generators p q).1
    ((motion p q).val.smul_mem t (generators p q).2))).symm

/-- Every vector in the complex affine chart at height `i` occurs in the slice. -/
public theorem slice_surj (x : Fin 4 → ℂ) (h₂ : x 2 = Complex.I) (h₃ : x 3 = 1) :
    ∃ z w : ℂ, slice z w = x := by
  refine ⟨(x 0 - Complex.I * x 1) / 2, (x 0 + Complex.I * x 1) / 2, ?_⟩
  funext i
  fin_cases i
  · change _ + _ = x 0
    ring
  · change Complex.I * (_ - _) = x 1
    ring_nf
    rw [Complex.I_sq]
    ring
  · exact h₂.symm
  · exact h₃.symm

end MathlibExt.Geometry.MotionIncidences
