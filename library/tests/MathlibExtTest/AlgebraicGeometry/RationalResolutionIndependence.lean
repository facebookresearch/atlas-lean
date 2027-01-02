/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RationalResolutionIndependence

/-! # Rationality on a second resolution -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.BirationalResolution
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalResolution
open WantedExt.AlgebraicGeometry.RationalResolutionWanted

universe u

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (.of k))) [IsIntegral X.left] [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (hX : IsNormalIntegral X.left)
  (R T : ResolutionModel X)

include hX

-- The two resolutions can be interchanged without a chosen map between them.
example : IsRationalResolution R ↔ IsRationalResolution T :=
  ⟨resolution_independence k X hX R T, resolution_independence k X hX T R⟩

-- Degree zero concerns the specified adjunction unit, not an arbitrary isomorphism.
example (h : IsRationalResolution R) : IsIso (structureUnit T.morphism.left) :=
  (resolution_independence k X hX R T h).1

-- A single nonzero positive direct image rules out rationality on every resolution.
example (n : ℕ) (h : ¬ IsZero (higherDirectImage T.morphism.left
    (structureModule T.source.left) (n + 1))) : ¬ IsRationalResolution R :=
  fun hr => h ((resolution_independence k X hX R T hr).2 _ (Nat.succ_pos n))
