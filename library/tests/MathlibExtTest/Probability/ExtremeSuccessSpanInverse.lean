/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtremeSuccessSpanInverse
import Mathlib.Tactic

/-! # Ordered success extremes under separate retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses independent sampling and first satisfied witnesses. The extreme-label observations, adjacency criterion and odds inverse are proved here. -/

namespace ExtremeSuccessSpanInverseTest
open MathlibExt.Probability.ExtremeSuccessSpanInverse
example : pairMass (fun i : Fin 3 ↦ (i.val:ℤ)) (fun _ ↦ 2) 0 2=12 := by
  unfold pairMass
  have sites : (Finset.univ.filter (fun k : Fin 3 ↦
      ((0 : ℤ) < k.val ∧ (k.val : ℤ) < 2) ∨ ((2 : ℤ) < k.val ∧ (k.val : ℤ) < 0)))={1} := by
    decide
  change (2:ℝ)*2*(∑ T ∈ (Finset.univ.filter (fun k : Fin 3 ↦
    ((0:ℤ) < k.val ∧ (k.val:ℤ) < 2) ∨ ((2:ℤ) < k.val ∧ (k.val:ℤ) < 0))).powerset,
      ∏ _ ∈ T,(2:ℝ))=12
  rw [sites,← Finset.prod_one_add]; norm_num
end ExtremeSuccessSpanInverseTest
