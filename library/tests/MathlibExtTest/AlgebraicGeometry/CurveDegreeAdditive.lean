/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveDegreeAdditive

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurvePositivity
open WantedExt.AlgebraicGeometry.CurveCohomologyCalculusWanted

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] (T : CurveTensorEulerInputs f)

example (L M : X.Modules) (hL : IsLineBundle L) (hM : IsLineBundle M) :
    degree f (moduleTensor X L M) (T.tensor_line L M hL hM) =
      degree f L hL + degree f M hM :=
  isDegreeAdditive f T L M hL hM

-- The existing tensor power formula now requires only the curve inputs.
example (L : X.Modules) (hL : IsLineBundle L) (n : ℕ) :
    degree f (power L n) (power_isLine f T L hL n) = n * degree f L hL :=
  degree_power f T (isDegreeAdditive f T) L hL n
