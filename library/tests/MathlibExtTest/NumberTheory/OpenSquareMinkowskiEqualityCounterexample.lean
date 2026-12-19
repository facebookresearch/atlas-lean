/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OpenSquareMinkowskiEqualityCounterexample

open MeasureTheory Set MetaMathlibExt

example : volume.real (Metric.ball (0 : Fin 2 → ℝ) 1) =
    4 * ZLattice.covolume (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 2)))) :=
  open_square_minkowski_equality_counterexample.2.2.2.2.1
