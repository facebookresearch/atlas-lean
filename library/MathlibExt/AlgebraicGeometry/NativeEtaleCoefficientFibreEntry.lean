/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

/-!
# Fibre entry for native étale coefficients

For a qcqs scheme `X`, the coefficient complexes on `X` map functorially into the
Grothendieck category of coefficient families, with constant projection to `op X`.
The statement retains the sheafification hypothesis, although the given coefficient
pseudofunctor already supplies the data needed for fibre entry.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GeneralArcCoverModels GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open Pseudofunctor.Grothendieck

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
/-- The native pseudofunctor unit/transport dictionary assembles into the original whole fibre-entry functor. -/
@[nolint unusedArguments]
def native_coefficient_fibre_entry (Λ : Type) [Ring Λ]
    [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
    (U : ∀ Y : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
    (C : CoefficientPseudofunctorSource Λ S U) (X : QcqsScheme) :
  CoefficientFibreEntrySource Λ S U C X where
  functor :=
    { obj := entryObject Λ S U C X
      map := entryMorphism Λ S U C X
      map_id := by
        intro F
        refine Hom.ext _ _ ?_ ?_
        · rfl
        simp [entryMorphism, entryObject]
      map_comp := by
        intro F G H f g
        apply Hom.ext _ _ (Category.comp_id _).symm
        -- Postcompose the fibre component of the right unit law with the transport of g.
        have h := Hom.congr (Category.comp_id (entryMorphism Λ S U C X f))
        simpa only [entryMorphism, categoryStruct_comp_fiber, categoryStruct_id_fiber,
          Functor.map_comp, Category.assoc] using!
          congrArg (fun k => k ≫ (eqToHom (C.object (op X)).symm).toFunctor.map g) h.symm }
  objects _ := rfl
  maps _ := by simp
  projection := rfl

end MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels
