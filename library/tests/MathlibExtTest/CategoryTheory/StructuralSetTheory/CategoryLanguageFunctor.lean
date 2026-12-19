/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageFunctor
import Mathlib.CategoryTheory.CodiscreteCategory
import Batteries.Tactic.Lint

/-! A fully faithful, essentially surjective functor that identifies distinct objects. -/

open CategoryTheory CategoryTheory.StructuralSetTheory.CategoryLanguage

namespace CategoryLanguageFunctorTests

private def collapse : Codiscrete Bool ⥤ Codiscrete (PUnit : Type 0) :=
  Codiscrete.functorOfFun (fun _ => PUnit.unit)

private instance instCollapseFull : collapse.Full where
  map_surjective _f := ⟨(), Subsingleton.elim _ _⟩

private instance instCollapseFaithful : collapse.Faithful where
  map_injective _ := Subsingleton.elim _ _

private instance instCollapseEssSurj : collapse.EssSurj where
  mem_essImage Y := ⟨⟨false⟩, ⟨Codiscrete.iso _ Y⟩⟩

-- Object equality of presentations distinguishes these categories; dependent formulas do not.
example : Codiscrete.mk false ≠ Codiscrete.mk true := by
  intro h
  cases h

example : collapse.obj ⟨false⟩ = collapse.obj ⟨true⟩ := rfl

-- This covers every dependent formula, including object and arrow quantification.
example {Γ : Context} (φ : Formula Γ) (a : Assignment Γ (Codiscrete Bool)) :
    φ.Realize a ↔ φ.Realize (a.map collapse) := φ.realize_iff_map collapse a

end CategoryLanguageFunctorTests

#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.ArrowTerm.realize_map
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.Formula.realize_iff_map

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageFunctor
