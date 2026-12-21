/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaTermination

/-!
# A phase-zero cycle in base two

Starting above the first few powers of two still forces a cycle in the reduced graph.
-/

open MetaMathlibExt

example : ∃ d u, Relation.TransGen (commaReducedGraphEdge 2) (d, u, 0) (d, u, 0) := by
  by_contra! h
  have ht := commaTerminating_of_no_cycle_through_zero 2 (by decide) h 16 (by decide)
  let f := fun n : ℕ => n + 2 * (n % 2) + 1
  refine ht.2.2 ⟨fun i => f^[i - 1] 16, by decide, by decide, rfl, ?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact isCommaSucc_two_iff.mpr (Function.iterate_succ_apply' f i 16)
