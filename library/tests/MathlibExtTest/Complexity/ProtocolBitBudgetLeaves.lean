/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProtocolBitBudgetLeaves
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y : Type*} (P : Protocol X Y) :
    (P.leaves.filter (fun t => t.count false ≤ 3 ∧ t.count true ≤ 2)).card ≤ 10 :=
  (protocol_bit_budget_leaves P 3 2).1
