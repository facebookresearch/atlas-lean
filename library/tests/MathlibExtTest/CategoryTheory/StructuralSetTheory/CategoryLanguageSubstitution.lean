/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageSubstitution
import Mathlib.CategoryTheory.Limits.Types.Products
import Batteries.Tactic.Lint

/-! Substitution tests that distinguish free variables from freshly bound variables. -/

open CategoryTheory CategoryTheory.StructuralSetTheory.CategoryLanguage

namespace CategoryLanguageSubstitutionTests

private abbrev loopContext : Context := ⟨1, 1, fun _ => 0, fun _ => 0⟩

private abbrev objectContext : Context := ⟨1, 0, Fin.elim0, Fin.elim0⟩

private def replaceLoopById : Substitution loopContext objectContext where
  obj _ := 0
  hom _ := .id 0

private def arrowBinder : Formula loopContext :=
  .allArrow 0 0 (.equal (.var 1) (.var 0))

-- The old loop becomes an identity; the freshly bound arrow remains variable zero.
example : arrowBinder.subst replaceLoopById =
    Formula.allArrow (Γ := objectContext) 0 0 (.equal (.id 0) (.var 0)) := rfl

-- The identity still belongs to the old object at index one, not the new object at zero.
example : (Formula.allObj (Γ := loopContext) (.equal (.var 0) (.id 1))).subst replaceLoopById =
    Formula.allObj (Γ := objectContext) (.equal (.id 1) (.id 1)) := rfl

-- Substitution retains the syntax of composition; category laws are interpreted separately.
example : (ArrowTerm.comp (Γ := loopContext) (.var 0) (.var 0)).subst replaceLoopById =
    ArrowTerm.comp (Γ := objectContext) (.id 0) (.id 0) := rfl

private def boolAssignment : Assignment objectContext (Type 0) where
  obj _ := Bool
  hom := Fin.elim0

private def boolSwap : Bool ≅ Bool where
  hom := ↾Bool.not
  inv := ↾Bool.not
  hom_inv_id := by ext b; cases b <;> rfl
  inv_hom_id := by ext b; cases b <;> rfl

private def boolSwapAssignment : AssignmentIso boolAssignment boolAssignment where
  objIso _ := boolSwap
  comm i := Fin.elim0 i

-- An isomorphism of an arrow-free assignment induces compatibility for the substituted
-- identity loop. Pullback interprets substituted terms, rather than just arrow variables.
example : (boolAssignment.pullback replaceLoopById).hom 0 ≫
    ((boolSwapAssignment.pullback replaceLoopById).objIso 0).hom =
      ((boolSwapAssignment.pullback replaceLoopById).objIso 0).hom ≫
        (boolAssignment.pullback replaceLoopById).hom 0 :=
  (boolSwapAssignment.pullback replaceLoopById).comm 0

-- Substitution retains the nontrivial object isomorphism.
example : ((boolSwapAssignment.pullback replaceLoopById).objIso 0).hom false = true := rfl

-- Capturing the bound variable would make this true. A fresh Bool.not arrow disproves it.
example : ¬(arrowBinder.subst replaceLoopById).Realize boolAssignment := by
  intro h
  change ∀ f : Bool ⟶ Bool, (𝟙 Bool) = f at h
  have hh := congrArg (fun f : Bool ⟶ Bool => f false) (h (↾Bool.not))
  change false = true at hh
  cases hh

end CategoryLanguageSubstitutionTests

#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.ArrowTerm.realize_subst
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.AssignmentIso.pullback
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.Formula.realize_subst

#lint only unusedArguments in
  MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageSubstitution
