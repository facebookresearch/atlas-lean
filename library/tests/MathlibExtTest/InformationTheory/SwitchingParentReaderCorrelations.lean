/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwitchingParentReaderCorrelations
import Mathlib.Tactic

/-! # Noisy readings of a switching two-parent oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two possible answering secrets, pp. 162–163; §3.5.4, pair moments, pp. 68–69. Vadhan asks about an oracle choosing between two secrets. The model is assumed; the examples check a pair correlation and show that the endpoint reader and link need not be separately identifiable. -/

namespace SwitchingParentReaderCorrelationsTest
open MathlibExt.InformationTheory.SwitchingParentReaderCorrelations
example : corr (fun _ ↦ 2/3) (fun i ↦ (1/2:ℝ)^i) 1 3 = 1/9 := by norm_num [corr]

-- Doubling the first reader's reliability and halving the first link preserves every
-- distinct-site pair correlation in this example.
example (i j : Fin 4) (h : i < j) :
    corr (fun _ ↦ 2/5) (fun k ↦ (1/2:ℝ)^k) i.val j.val=
      corr (fun k ↦ if k=0 then 4/5 else 2/5)
        (fun k ↦ if k=0 then 1 else (1/2:ℝ)^k/2) i.val j.val := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (by revert h; decide) | norm_num [corr]
end SwitchingParentReaderCorrelationsTest
