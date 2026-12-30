/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PacketPartition

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real

example (f : ℕ → ℂ) (hf : ∀ d ≤ 3, f d = 0)
    (hb : ∀ k ∈ Icc (1 : ℕ) 8, ‖∑ d ∈ Ioc (k * 3) ((k + 1) * 3) ∩ Icc 1 8, f d‖ ≤ 1 / k) :
    ‖∑ d ∈ Icc 1 8, f d‖ ≤ 1 + log 8 := by
  simpa using sum_packets (by decide : 1 ≤ 3) zero_le_one f hf hb

example : Ioc (2 * 3) ((2 + 1) * 3) ∩ Icc (1 : ℕ) 8 = {7, 8} := by
  decide
