/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedRawParityEntryBudget
import Mathlib.Tactic

-- With two slots this erasure pair makes zero and one parity send equally good, but not two.
example (k : ℕ) :
    let loss := fun j : ℕ => ((1/2:ℝ)^(2-j))^2 + 2*(1/2:ℝ)^(2-j)*(1-(1/2:ℝ)^(2-j))*(3/8:ℝ)^j
    (k≤2 ∧ ∀ j≤2, loss k≤loss j) ↔ k=0 ∨ k=1 := by
  have h := @InformationTheory.paired_raw_parity_entry_budget (1/2) (3/8)
    (by norm_num) (by norm_num) (by norm_num) 1
  exact h.2.2.1 (by norm_num) k
