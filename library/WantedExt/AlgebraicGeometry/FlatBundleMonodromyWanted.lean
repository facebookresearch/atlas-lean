/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels

/-!
# Wanted actual local-system and flat-bundle monodromy constructions

The stalk transport and fibre evaluation are fixed on every actual
local section and path. The fundamental groupoid and its path classes
are native. This supplies the monodromy operation of the same actual
flat connection used by the compact Kähler Higgs comparison.
-/

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M]

/-- The same actual locally constant sheaf has native path-groupoid transport fixed on every local path. -/
def_wanted native_local_system_monodromy (G : CoefficientSheaf (M := M))
    (h : LocallyConstantFinite G) : StalkMonodromySource G
