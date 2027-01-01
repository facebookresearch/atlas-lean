/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonFormalDeRhamModels

/-! Tests for the restrictions and comparison maps of formal de Rham hypermodels. -/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open MathlibExt.AlgebraicGeometry.FormalDeRhamModels
open MathlibExt.AlgebraicGeometry.RelativeDeRhamModels
open WantedExt.AlgebraicGeometry.GeneralPrismaticComparison

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) (X : FormalScheme p P.ring P.ideal)

-- The empty wedge at the first transition restricts the coefficient itself.
example (U : (level p P X 1).left.Opensᵒᵖ) (a : (level p P X 1).left.presheaf.obj U) :
    let S := formalDeRhamModels p P X
    ((S.restriction 0).f 0).hom.app U
      (Differential.sheafGenerator P.Residue _ (S.differential 1) 0 U a Fin.elim0) =
    Differential.sheafGenerator P.Residue _ (S.differential 0) 0
      (op (transitionScheme p P X 0 ⁻¹ᵁ U.unop))
      ((transitionScheme p P X 0).app U.unop a) Fin.elim0 := by
  intro S
  refine (S.generator 0 0 U a Fin.elim0).trans ?_
  exact congrArg (Differential.sheafGenerator P.Residue _ (S.differential 0) 0 _ _)
    (funext fun i ↦ i.elim0)

example (n : ℕ) : QuasiIso (((sections P.Residue (level p P X n) ⋙
    liftModules P.Residue).mapHomologicalComplex (.up ℕ)).map
      ((formalDeRhamModels p P X).toInjective n)) := by infer_instance

noncomputable example (n : ℕ) :
    let S := formalDeRhamModels p P X
    Homotopy (S.unit (n + 1) ≫ S.comparison n)
      (S.restriction n ≫ ((pushforward p P X n).mapHomologicalComplex (.up ℕ)).map (S.unit n)) :=
  (formalDeRhamModels p P X).unit_square n
