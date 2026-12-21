/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.AlmostComplexStructure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for almost complex structures on real vector spaces

These examples check the standard structure on `ℝ²`, its complex scalar multiplication and complex
dimension, the absence of real eigenvalues and of almost complex structures in odd dimension, the
automorphism `J` with inverse `-J`, the conjugate structure, the right-angle rotation of an
oriented Euclidean plane, and the round trips between almost complex structures and complex
structures.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.AlmostComplexStructure

/-- The standard almost complex structure `(x, y) ↦ (-y, x)` on `ℝ²`. -/
noncomputable def planeRotation : _root_.AlmostComplexStructure (ℝ × ℝ) where
  toLinearMap := (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  apply_apply' v := by ext <;> simp

theorem planeRotation_apply (x y : ℝ) : planeRotation (x, y) = (-y, x) := rfl

-- Its complex scalar multiplication: `(a + b i) • (x, y) = (a x - b y, a y + b x)`.
example (z : ℂ) (x y : ℝ) :
    (letI := planeRotation.complexModule; z • (x, y)) =
      (z.re * x - z.im * y, z.re * y + z.im * x) := by
  rw [_root_.AlmostComplexStructure.complexModule_smul]
  ext
  · simp [planeRotation_apply]
    ring
  · simp [planeRotation_apply]

-- `ℝ²` with this structure is a one-dimensional complex vector space.
example : (letI := planeRotation.complexModule; Module.finrank ℂ (ℝ × ℝ)) = 1 := by
  have h := planeRotation.finrank_eq_two_mul
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

-- An almost complex structure has no real eigenvalue.
example {v : ℝ × ℝ} {c : ℝ} (h : planeRotation v = c • v) : v = 0 :=
  planeRotation.eq_zero_of_apply_eq_smul h

-- There is no almost complex structure on `ℝ`, whose dimension is odd.
example : IsEmpty (_root_.AlmostComplexStructure ℝ) := by
  refine ⟨fun J => ?_⟩
  have h := J.even_finrank
  rw [Module.finrank_self] at h
  exact Nat.not_even_one h

-- Multiplication by `i` on a complex vector space, and its conjugate.
example {W : Type*} [AddCommGroup W] [Module ℂ W] (w : W) :
    (-_root_.AlmostComplexStructure.ofComplexModule W) w = -(Complex.I • w) := rfl

-- Multiplication by `i` recovers the complex structure of `ℂⁿ`.
example (n : ℕ) :
    (_root_.AlmostComplexStructure.ofComplexModule (Fin n → ℂ)).complexModule =
      (inferInstance : Module ℂ (Fin n → ℂ)) :=
  _root_.AlmostComplexStructure.complexModule_ofComplexModule

-- `J` is a linear automorphism with inverse `-J`, and conjugating twice gives `J` back.
example (J : _root_.AlmostComplexStructure (ℝ × ℝ)) (v : ℝ × ℝ) :
    J.toLinearEquiv.symm v = -J v :=
  J.toLinearEquiv_symm_apply v
example (J : _root_.AlmostComplexStructure (ℝ × ℝ)) : -(-J) = J := neg_neg J

-- The algebra homomorphism `ℂ →ₐ[ℝ] Module.End ℝ (ℝ × ℝ)` sends `i` to `J`.
example (J : _root_.AlmostComplexStructure (ℝ × ℝ)) : J.toAlgHom Complex.I = J.toLinearMap :=
  J.toAlgHom_I

-- The induced complex structure extends the real one.
example (J : _root_.AlmostComplexStructure (ℝ × ℝ)) :
    letI := J.complexModule; IsScalarTower ℝ ℂ (ℝ × ℝ) :=
  J.isScalarTower

-- The right-angle rotation of an oriented Euclidean plane is an almost complex structure.
/-- The almost complex structure given by the right-angle rotation of an oriented plane. -/
noncomputable def rightAngle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) :
    _root_.AlmostComplexStructure E where
  toLinearMap := o.rightAngleRotation.toLinearEquiv.toLinearMap
  apply_apply' := o.rightAngleRotation_rightAngleRotation

-- `dim_ℝ V = 2 dim_ℂ V` agrees with Mathlib's `finrank_real_of_complex` for multiplication by `i`.
example (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module.finrank ℝ W = 2 * Module.finrank ℂ W := by
  rw [(_root_.AlmostComplexStructure.ofComplexModule W).finrank_eq_two_mul,
    _root_.AlmostComplexStructure.complexModule_ofComplexModule]

example (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module.finrank ℝ W = 2 * Module.finrank ℂ W :=
  finrank_real_of_complex W

-- An almost complex structure is multiplication by `i` for the complex structure it induces.
example (J : _root_.AlmostComplexStructure (ℝ × ℝ)) :
    (letI := J.complexModule; haveI := J.isScalarTower;
      _root_.AlmostComplexStructure.ofComplexModule (ℝ × ℝ)) = J :=
  J.ofComplexModule_complexModule

end MathlibExtTest.LinearAlgebra.AlmostComplexStructure
