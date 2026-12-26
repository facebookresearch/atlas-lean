/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.ParametrizedRecursion
import Batteries.Tactic.Lint

/-! Parameter retention and axiom diagnostics for parametrized recursion. -/

open CategoryTheory CategoryTheory.StructuralSetTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasTerminal C]
  {A X : C} [Closed A] (N : NaturalNumbersObject C)

-- Resetting to the parameter-dependent initial value at each step retains that parameter.
-- Only the parameter object needs to be exponentiable.
example (z : A ⟶ X) : N.paramRecMap z (fst A X ≫ z) = fst A N.obj ≫ z := by
  symm
  apply N.paramRecMap_unique
  · simp
  · simp

#print axioms CategoryTheory.StructuralSetTheory.NaturalNumbersObject.parametrized_recursion
#print axioms CategoryTheory.StructuralSetTheory.NaturalNumbersObject.paramRecMap_unique

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.ParametrizedRecursion
