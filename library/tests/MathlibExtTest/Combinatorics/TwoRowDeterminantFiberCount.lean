/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TwoRowDeterminantFiberCount
import Mathlib.Tactic

/-! # Singular evaluations of two affine row pencils

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1.1, Algorithm 2.7, bipartite matching by determinant evaluation, pp. 15–16. Vadhan evaluates a determinant with variables on graph edges. The exact two-row pencil fiber count is proved here. -/

namespace TwoRowDeterminantFiberCountTest
open MathlibExt.Combinatorics.TwoRowDeterminantFiberCount
example (x y : ℚ) : pencil (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 ![0,0] ![1,0] ![0,0] ![0,1] x y=
    x*y := by simp [pencil,Matrix.det_fin_two,Matrix.updateRow_apply]
end TwoRowDeterminantFiberCountTest
