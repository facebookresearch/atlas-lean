/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PooledSymbolListBudget
import Mathlib.Tactic

/-! # Pooled prediction lists for aligned symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.3, Construction 5.27 and list agreement, pp. 152–153. Vadhan relates coordinate agreement to membership in a set of tagged symbols. The pooled allocation with a compulsory prediction in each row is proved here. -/

open MathlibExt.InformationTheory.PooledSymbolListBudget
namespace PooledSymbolListBudgetTest
-- One input row, with masses 3 and 1: predicting only the larger symbol covers mass three.
example : score (fun (_ : Unit) (a : Bool) ↦ if a then 3 else 1) (fun _ ↦ {true})=3 := by
  norm_num [score]
end PooledSymbolListBudgetTest
