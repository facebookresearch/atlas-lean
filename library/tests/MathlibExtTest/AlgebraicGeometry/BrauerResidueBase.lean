/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerResidueBase

noncomputable section

open AlgebraicGeometry BrauerCoefficients BrauerCorestriction
open BrauerZeroCycles IntegerSchemeChow

variable {k : Type} [Field k] (X : FieldScheme k) (x : ZeroPoint X)

example : letI := (residueBaseMap X x).toAlgebra
    FiniteDimensional k (X.scheme.left.residueField x.val) :=
  residueBaseMap_finite X x

example [PerfectField k] (a : k) :
    residueEmbedding X x (residueBaseMap X x a) = algebraMap k (SeparableClosure k) a := by
  let := (residueBaseMap X x).toAlgebra
  exact (residueEmbedding X x).commutes a
