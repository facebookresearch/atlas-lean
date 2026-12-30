/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntegralParityPanel
import Mathlib.Tactic

/-! # Fixed-denominator parity coupling of empirical bit panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan models finite uniform seed samplers. The integral coupling and parity obstruction for several column inventories are derived here. -/

namespace IntegralParityPanelTest
open Finset MathlibExt.Probability.IntegralParityPanel
open scoped symmDiff

-- Three singleton columns on four tickets cannot mark exactly two odd tickets.
-- On doubling, three two-ticket columns give exactly the prescribed first four odd tickets.
example : ¬ ∃ xs : List (Finset (Fin 4)), xs.map card = [1,1,1] ∧
    xs.foldr (· ∆ ·) ∅ = {0,1} := by
  have h := multipliers 4 2 [1,1,1] (by simp) (by decide) 1 (by decide)
    ({0,1} : Finset (Fin 4)) (by decide)
  intro e; have p := (h.1 (by simpa using e)).1; norm_num at p

example : ∃ xs : List (Finset (Fin 8)), xs.map card = [2,2,2] ∧
    xs.foldr (· ∆ ·) ∅ = {0,1,2,3} := by
  exact ⟨[{0,4},{1,4},{2,3}],by decide,by decide⟩

end IntegralParityPanelTest
