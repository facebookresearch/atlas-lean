/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.PrimitiveFactors
import Mathlib.Tactic.NormNum

/-! # Prime powers in geometric sum lengths -/

namespace MetaMathlibExt.OddPerfectSupport

example : 11 ∈ residue 77 5 := by
  rw [residue, Finset.mem_filter, Nat.mem_primeFactors]
  decide

example (N E p : ℕ) (h : Candidate N E) (hp : p ∈ N.primeFactors) :
    (N.factorization p + 1).factorization 5 ≤ ((residue N 25).erase p).card + 1 := by
  have := h.levels hp Nat.prime_five le_rfl (by decide : 1 ≤ 2)
  norm_num at this
  omega

end MetaMathlibExt.OddPerfectSupport
