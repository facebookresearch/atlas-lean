/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HierarchicalTicketAgreement
import Mathlib.Tactic

/-! # Integral pair counts across a binary ticket hierarchy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64. Vadhan considers joint readings on pairs of labels. The local-to-global construction for prescribed agreement counts is local. -/

namespace HierarchicalTicketAgreementTest
open MathlibExt.Combinatorics.HierarchicalTicketAgreement

-- Four leaves; both sides have four tickets. The two subtrees have opposite surpluses.
private def plan (x : ℕ) : Audit := .fork 4
  (.fork x (.leaf 2 0 0) (.leaf 0 2 0)) (.fork 1 (.leaf 0 2 0) (.leaf 2 0 0))

example : ∃ M : Multiset (List Bool × List Bool),
    M.map Prod.fst = stock (plan 1) false ∧ M.map Prod.snd = stock (plan 1) true ∧
    reads (plan 1) M := by
  apply realize <;> norm_num [fits, stock, quota, plan]

-- Filling the left subtree leaves no first or second ticket there for a crossing;
-- the unchanged right quota then prevents the bank from using both full stocks.
example : ¬ fits (plan 2) := by norm_num [fits, stock, quota, plan]

end HierarchicalTicketAgreementTest
