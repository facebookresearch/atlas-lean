/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperLineBundleCohomologyFinite

/-! # Tests of the finiteness of line-bundle cohomology on proper schemes -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open WantedExt.AlgebraicGeometry.HermitianModels

variable {k : Type} [Field k]

-- The point itself: both cohomology groups of its structure sheaf are finite-dimensional.
example : FiniteDimensional k (cohomology (𝟙 (Spec (.of k))) (structureModule _) 0) ∧
    FiniteDimensional k (cohomology (𝟙 (Spec (.of k))) (structureModule _) 1) :=
  (geometricCurveFinite (𝟙 _) _ (isLineBundle_structureModule _)).2.2

-- A proper curve, not assumed smooth, reduced or projective.
example {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [IsProperCurve f] (L : Y.Modules)
    (hL : IsLineBundle L) : FiniteDimensional k (cohomology f L 1) :=
  (geometricCurveFinite f L hL).2.1

-- A finite extension of fields is proper, whatever its separability.
example {K : Type} [Field K] (φ : k →+* K) (hφ : φ.Finite) :
    FiniteDimensional k
      (cohomology (Spec.map (CommRingCat.ofHom φ)) (structureModule (Spec (.of K))) 0) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := (IsFinite.SpecMap_iff _).mpr hφ
  exact (geometricCurveFinite _ _ (isLineBundle_structureModule _)).1
