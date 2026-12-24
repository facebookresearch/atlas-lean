/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PeriodicLetterStrideReturnRootFits
public meta import CSLibExt.Computability.Automata.PeriodicLetterStrideReturnRootFits

import Mathlib.Tactic
open StrideReturn

example (a : ℕ → ℤˣ) (h : ∀ i, a (i+2) = a i) : walk a 0 2 = walk a 1 2 := by
  have e : a 2 = a 0 := h 0
  change a 1 * (a 0 * 1) = a 2 * (a 1 * 1)
  rw [e, mul_one, mul_one, mul_comm]

example (f : ℕ → ℕ) : winding f 2 = f 0 + f 1 := by simp [winding]
