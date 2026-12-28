/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnchoredTriangleNoise
import Mathlib.Tactic

/-! # Sparse transition stability from anchored triangle odds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds powers of regular walk tables. The stability bound from noisy normalized return triangles is local. -/

namespace AnchoredTriangleNoiseTest

private def K : Fin 3 → Fin 3 → ℚ := ![![1/2,1/4,1/4], ![1/2,1/2,0], ![1/2,0,1/2]]
private def H : Fin 3 → Fin 3 → ℚ := ![![1/2,1/4,1/4], ![11/20,9/20,0], ![1/2,0,1/2]]
private def read (P : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) :=
  (P 0 i * P i j * P j 0) / (P 0 0 * P 0 j * P j 0)

-- All nine odds fit factor 10/9; a positive reading changes, two routes are impossible,
-- and both the reference and rival send every state to the anchor with mass at least 1/2.
example (i j : Fin 3) : read H i j ≤ 10/9 * read K i j ∧ read K i j ≤ 10/9 * read H i j := by
  fin_cases i <;> fin_cases j <;> norm_num [read, K, H]

example : read H 1 1 = 9/10 * read K 1 1 ∧ read H 2 1 = 0 ∧ read K 1 0 ≠ read H 1 0 := by
  norm_num [read, H, K]

end AnchoredTriangleNoiseTest
