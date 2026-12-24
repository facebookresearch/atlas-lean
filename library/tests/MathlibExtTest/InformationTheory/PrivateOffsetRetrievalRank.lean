/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateOffsetRetrievalRank
import Mathlib.Tactic

/-! # Coordinate retrieval with translated addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, pp. 272–273. Vadhan formulates replicated private retrieval with request-independent single-server query laws. The sufficiency direction with linear tables and the uniform query laws follow the Hadamard-code local corrector of §7.5.1 (proof of Proposition 7.40, Algorithm 7.41, p. 244), which Problem 7.6 turns into replicated retrieval; the necessity direction, for linearly dependent offsets and possibly nonlinear tables, was not found in this book. -/

open MathlibExt.InformationTheory.PrivateOffsetRetrievalRank
namespace PrivateOffsetRetrievalRankTest
-- A zero offset cannot retrieve a one, even if the answer table is arbitrary.
example (f : ZMod 2 → ZMod 2) : ¬works (fun _ : Unit ↦ (0:ZMod 2)) (fun _ ↦ 1) f := by
  intro h; have bad := h () 0; simp at bad
end PrivateOffsetRetrievalRankTest
