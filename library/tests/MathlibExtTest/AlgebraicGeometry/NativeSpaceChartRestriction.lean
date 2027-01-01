/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeSpaceChartRestriction

/-!
# Tests for restriction to one chart

Assuming `EtaleStructureSource S` for every scheme `S` and `SiteSource X` for the chosen space,
check the chart and ring maps, the action on module sections, and preservation of kernels and
cokernels. No global system of chart restrictions is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

universe u

variable (O : ∀ S : Scheme.{u}, EtaleStructureSource S) (X : SourceSpace.{u})
  [SiteSource X] (U : EtaleChart X)

local notation "R" => native_space_chart_restriction O X U

example (Z : U.scheme.Etale) : HEq ((R).reindex.obj Z).map (represented.map Z.hom ≫ U.map) :=
  (R).object_map Z

example (Z : U.scheme.Etale) : IsIso ((R).ringMap.hom.app (op Z)) := by
  rw [(R).ringMap_eq]
  exact ((forget₂ CommRingCat RingCat).mapIso
    (Scheme.Γ.mapIso (eqToIso ((R).scheme_eq Z)).op)).isIso_hom

example {M N : Modules X} (f : M ⟶ N) (Z : U.scheme.Etale) :
    ((chartModuleRestriction R).map f).val.app (op Z) =
      (ModuleCat.restrictScalars ((R).ringMap.hom.app (op Z)).hom).map
        (f.val.app (op ((R).reindex.obj Z))) := rfl

example {M N : Modules X} (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (chartModuleRestriction R) := inferInstance

example {M N : Modules X} (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (chartModuleRestriction R) := inferInstance
