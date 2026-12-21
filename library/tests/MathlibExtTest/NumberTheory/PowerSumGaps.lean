/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerSumGaps
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

-- Exercise the quantitative bound independently of the existential witness.
private theorem gaps_at_small_rational (x : ℕ → ℝ) (hx : StrictMono x)
    (hs : Set.range x = {∑ i ∈ S, (1001 / 1000 : ℝ) ^ i | S : Finset ℕ}) :
    Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0) :=
  MetaMathlibExt.tendsto_power_sum_gaps (q := 1001 / 1000) (by norm_num) (by norm_num) x hx hs

-- At the excluded endpoint the natural numbers enumerate the sums, with unit gaps.
private theorem gaps_at_one :
    StrictMono (fun n : ℕ => (n : ℝ)) ∧
    Set.range (fun n : ℕ => (n : ℝ)) = {∑ i ∈ S, (1 : ℝ) ^ i | S : Finset ℕ} ∧
    ∀ n : ℕ, (↑(n + 1) : ℝ) - n = 1 := by
  refine ⟨fun _ _ h => Nat.cast_lt.mpr h, Set.ext fun y => ?_, fun n => by simp⟩
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨Finset.range n, by simp⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S.card, by simp⟩
