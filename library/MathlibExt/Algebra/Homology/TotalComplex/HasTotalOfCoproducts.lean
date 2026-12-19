/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.GradedObject

/-! Ordinary coproducts on the diagonal fibers give existence of total complexes. -/

open CategoryTheory Limits

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts C]
variable {I₁ I₂ I₁₂ : Type} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
variable (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]

/-- Every diagonal is an ordinary small coproduct in C. -/
theorem hasTotal_of_hasCoproducts (K : HomologicalComplex₂ C c₁ c₂) :
    K.HasTotal c₁₂ := by
  change ∀ n : I₁₂, HasCoproduct
    (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c₁₂) n)
  intro n
  infer_instance

end HomologicalComplex₂
