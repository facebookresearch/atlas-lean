/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.TricomiType
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the change of type across the Tricomi line

* At the point `(1, 0)` the covector `(0, 1)` has quadratic form `1`.
* At the point `(-1, 0)` the eigenvalues have opposite signs.
* On the line `x = 0` the coefficient matrix has rank one.
-/

namespace MathlibExtTest.Analysis.PDE.TricomiType

open Matrix MathlibExt.Analysis.PDE.TricomiType
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

/-- In the elliptic half-plane, the covector `(0, 1)` has positive quadratic form. -/
example : 0 < quadForm !![(1 : ℝ), 0; 0, (![1, 0] : Fin 2 → ℝ) 0] ![0, 1] :=
  (tricomi_change_of_type.2.2.1 ![1, 0] (tricomi_change_of_type.2.1 ![1, 0]) (by simp)).2 ![0, 1]
    (fun h => by simpa using congrFun h 1)

/-- In the hyperbolic half-plane, the two eigenvalues have opposite signs. -/
example (hA : (!![(1 : ℝ), 0; 0, (![-1, 0] : Fin 2 → ℝ) 0]).IsHermitian) :
    hA.eigenvalues 0 * hA.eigenvalues 1 < 0 :=
  (tricomi_change_of_type.2.2.2.1 ![-1, 0] hA (by simp)).1

/-- On the Tricomi line, the coefficient matrix has rank one. -/
example (y : ℝ) : (!![(1 : ℝ), 0; 0, (![0, y] : Fin 2 → ℝ) 0]).rank = 1 :=
  (tricomi_change_of_type.2.2.2.2 ![0, y] (tricomi_change_of_type.2.1 ![0, y]) (by simp)).1

end MathlibExtTest.Analysis.PDE.TricomiType
