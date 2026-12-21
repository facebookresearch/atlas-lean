/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlockedDisjointnessTradeoff

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (A : Finset (Fin 1 → Fin 3 × Bool)) (B : Finset (Fin 1 → Fin 3 → Bool))
    (hb : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, ∀ i, b i (a i).1 ≠ (a i).2) :
    ∃ d, A.card ≤ d ∧ B.card * 2 ^ d ≤ 8 := by
  simpa using blocked_disjointness_tradeoff (k := 1) (t := 3) (by decide) A B hb h
