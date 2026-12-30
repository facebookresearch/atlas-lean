/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsExteriorTheory
import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma

/-!
# Tests of the exterior derivative of smooth forms

Instance resolution finds the laws of the exterior derivative on a real and on a complex manifold.
The square of the exterior derivative is then zero with no hypothesis on the calculus of forms, and
on the line the exterior derivative of a function is its derivative.
-/

namespace MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsExteriorTheory

open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms DifferentialForm
open scoped Manifold ContDiff

example : ExteriorTheory ℝ (EuclideanSpace ℝ (Fin 2))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  inferInstance

example : ExteriorTheory ℂ (ℂ × ℂ) (ℂ × ℂ) := inferInstance

example (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (p : ℕ) (α : GlobalForms ℝ E M p) :
    d ℝ E M (p + 1) (d ℝ E M p α) = 0 :=
  (dToClosed ℝ E M p α).2

example (f : ℝ → ℝ) (α : GlobalForms ℝ ℝ ℝ 0) (hα : ∀ x v, α.1 ⟨x, trivial⟩ v = f x) (x : ℝ) :
    (d ℝ ℝ ℝ 0 α).1 ⟨x, trivial⟩ (fun _ ↦ (1 : ℝ)) = deriv f x := by
  have h : extendByZero α.1 = fun z ↦ .constOfIsEmpty ℝ ℝ (Fin 0) (f z) := by
    ext z
    simpa [extendByZero] using! hα z _
  change exteriorDerivative ℝ ℝ ℝ α.1 ⟨x, trivial⟩ (fun _ ↦ (1 : ℝ)) = _
  rw [exteriorDerivative_apply_eq_extDeriv, h, extDeriv_constOfIsEmpty]
  rfl

end MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsExteriorTheory
