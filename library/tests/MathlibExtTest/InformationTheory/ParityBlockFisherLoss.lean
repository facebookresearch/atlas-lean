/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParityBlockFisherLoss
import Mathlib.Tactic

open InformationTheory

-- At bias 1/4 the two-trial parity retains only 2/5 of the available information.
example : let Q := fun n (x : ℝ) => Nat.rec (motive := fun _ => ℝ) 0 (fun _ u => u*(1-x)+(1-u)*x) n
    (deriv (Q 2) (1/4))^2/(Q 2 (1/4)*(1-Q 2 (1/4))) = 64/15 := by
  intro Q
  have h := (parity_block_fisher_loss (1/4) ⟨by norm_num,by norm_num⟩).2.1 1
  convert h using 1; norm_num [Finset.sum_range_succ]
