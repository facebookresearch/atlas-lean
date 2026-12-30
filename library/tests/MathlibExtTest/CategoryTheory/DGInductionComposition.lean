/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.CategoryTheory.DGInductionComposition

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B C : DGCat k} {f : A ⟶ B} {g : B ⟶ C}
  {Tf : EnvelopingMap f} {Tg : EnvelopingMap g} {Tfg : EnvelopingMap (f ≫ g)}
  {Rf : RestrictionModel Tf.functor} {Rg : RestrictionModel Tg.functor}
  {Rfg : RestrictionModel Tfg.functor}
  (Lf : ExtensionModel Tf.functor Rf) (Lg : ExtensionModel Tg.functor Rg)
  (Lfg : ExtensionModel Tfg.functor Rfg)
  (R : RestrictionCompositionModel f g Tf Tg Tfg Rf Rg Rfg)
  (M : DGDerivedModules k (enveloping A A))

local notation "K" => dg_induction_composition k A B C f g Tf Tg Tfg Rf Rg Rfg Lf Lg Lfg R

-- The mate condition alone pins down the constructed map.
example (m : (Lfg.functor.obj M).obj ⟶ (Lg.functor.obj (Lf.functor.obj M)).obj)
    (h : (Lfg.homIso M _).hom.f 0 (moduleCycle m) = compositionUnit Lf Lg R M) :
    m = (K).map M := by
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  apply Subtype.ext
  apply ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
    (Lfg.homIso M (Lg.functor.obj (Lf.functor.obj M)).obj)).toLinearEquiv.injective
  exact h.trans ((K).mate_eq M).symm

-- The supplied inverse is strict, not just up to a nontrivial homotopy.
example : ((K).equivalence M).left = 0 ∧ ((K).equivalence M).right = 0 := ⟨rfl, rfl⟩
