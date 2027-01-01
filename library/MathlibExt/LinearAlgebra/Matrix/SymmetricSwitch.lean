/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The symmetric switch matrix

`Matrix.symmetricSwitch q` is the matrix with rows `(1 - q, q)` and `(q, 1 - q)`. For `q ∈ [0, 1]`
it is the transition matrix of a chain with two states that switches with probability `q`.
-/

@[expose] public section

namespace Matrix

/-- **Symmetric switch matrix.** The matrix with rows `(1 - q, q)` and `(q, 1 - q)`, for a real
number `q`. -/
def symmetricSwitch (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - q, q; q, 1 - q]

end Matrix
