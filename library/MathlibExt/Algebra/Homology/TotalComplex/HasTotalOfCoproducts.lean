/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.TotalComplexExact
public import Mathlib.CategoryTheory.GradedObject

/-! Ordinary coproducts on the diagonal fibers give existence of total complexes. -/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable {I₁ I₂ I₁₂ : Type} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
variable (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]

/-- Every diagonal is an ordinary small coproduct in C. -/
theorem hasTotal_of_hasCoproducts (K : HomologicalComplex₂ C c₁ c₂) :
    K.HasTotal c₁₂ :=
  HomologicalComplex₂.hasTotal_of_colimit_fibers (c₁₂ := c₁₂) K

end HomologicalComplex₂
