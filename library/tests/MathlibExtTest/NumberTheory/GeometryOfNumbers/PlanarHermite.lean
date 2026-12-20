/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.PlanarHermite

example : (2 / Real.sqrt 3) ∈ {r : ℝ | ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ) (h : Y.PosDef),
    r = h.succMin 0 / Real.sqrt Y.det} := Matrix.isGreatest_planar_hermite_invariant.1
