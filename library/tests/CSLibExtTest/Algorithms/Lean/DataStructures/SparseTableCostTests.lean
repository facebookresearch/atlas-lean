/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SparseTableCost

/-! # Sparse table costs and least minimizing indices -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SparseTableCostTests

open Cslib.Algorithms.Lean.SparseTable
open Cslib.Computability.Machines.WordRAM

private def xs : Array ℕ := #[0, 7, 2, 2, 9]

example : (logTable 5).ret = #[0, 0, 1, 1, 2, 2] ∧ (logTable 5).time = 6 := by decide

example : ((preprocess xs).ret.1.levels.toList.map Array.size) = [5, 4, 2] := by
  rw [preprocess_level_sizes]
  decide

-- Five input tags, six log slots, three headers and eleven level entries.
example : (preprocess xs).time = 25 := by decide +kernel

example : 4 * (preprocess xs).time ≤ 4 * (7 * (5 * 2)) :=
  (preprocess_cost xs (by decide) 4).2.1

example : (Op.shl.eval (BitVec.ofNat 8 1) (BitVec.ofNat 8 (Nat.log2 5))).toNat = 4 :=
  ((word_shifts xs (c := 4) (w := 8) (by decide) (by decide +kernel)).2 5 (by decide) (by decide)).2

-- The global minimum is excluded. The first tie wins for overlapping and coincident blocks.
example : (queryIndex (preprocess xs).ret 1 4).ret = some 2 := by decide +kernel
example : (queryIndex (preprocess xs).ret 1 5).ret = some 2 := by decide +kernel
example : (queryIndex (preprocess xs).ret 3 4).ret = some 3 := by decide +kernel

example : (queryIndex (preprocess xs).ret 1 4).time = 8 :=
  (queryIndex_spec xs (a := 1) (b := 4) (by decide) (by decide)).1

example : (queryIndex (preprocess #[(42 : ℕ)]).ret 0 1).ret = some 0 := by decide +kernel

end Cslib.Algorithms.Lean.SparseTableCostTests
