/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HeisenbergPowerProduct

private def A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 5; 0, 1, -3; 0, 0, 1]
private def B : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, -4; 0, 1, 3; 0, 0, 1]

example : (A ^ 0) 0 2 = 0 := by decide
example : (A ^ 2) 0 2 = 4 := by decide
example : (A ^ 2 * B ^ 0 * A) 0 2 = -3 := by decide
example : (B * A ^ 2) 0 2 = 6 := by decide

example : (A ^ 2 * B) 0 2 = 12 := by
  have h := (Matrix.heisenberg_prod_pow_central ![2, -1] ![-3, 3] ![5, -4]).1 ![2, 1]
  have hv := h.trans (show _ = (12 : ℤ) from by decide)
  simpa [List.ofFn_succ, A, B] using hv
