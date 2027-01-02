/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.NumberTheory.Padics.PadicIntegers
import MathlibExt.RingTheory.AdicCompletion.SpanSingleton

/-! The `p`-adic integers are complete for the powers of `p`. -/

open IsLocalRing

example (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    IsAdicComplete (Ideal.span {(p : ℤ_[p]) ^ n}) ℤ_[p] := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  exact IsAdicComplete.span_singleton_of_mem (Ideal.pow_mem_of_mem _ hp n (Nat.pos_of_ne_zero hn))
