/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Sums

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {V : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

example : QuasiIso (P.comparison (Family.free R (Family.discrete (ULift.{u} ℕ)))) :=
  ConeExact.quasiIso fun i j t _ _ => P.discrete_exact _ i j t

example : ConeExact (P.comparison (Family.free R (Family.discrete PEmpty.{u+1}))) (-1) 0 1 :=
  P.discrete_exact _ _ _ _
