/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.WalkMaxima
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # Finite attainment, unbounded growth and a supremum approached from below -/

open Filter ProbabilityTheory.ReflectedWalk
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
open scoped ENNReal Topology

namespace MathlibExtTest.Probability.Queueing.WalkMaxima

example {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : runningMax X 0 ω = 0 := by
  simp [runningMax]

-- A rise followed by a larger fall distinguishes the forward and reversed maxima.
example : runningMax (fun i _ => if i = 0 then 3 else -5) 2 () = 3 := by
  norm_num [runningMax, show List.range 2 = [0, 1] by rfl, max_def]

-- Nonpositive increments leave the empty sum greatest for every horizon.
example {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (hx : ∀ i, X i ω ≤ 0) :
    (∀ n, runningMax X n ω = 0) ∧ allTimeSup X ω = 0 := by
  have hs (k : ℕ) : randomWalkPartialSum X k ω ≤ 0 := by
    unfold randomWalkPartialSum
    exact Finset.sum_nonpos fun i _ => hx i
  constructor
  · intro n
    have h := isGreatest_runningMax X n ω
    obtain ⟨k, _, heq⟩ := h.1
    refine le_antisymm (heq.symm.le.trans (hs k)) ?_
    exact h.2 ⟨0, Set.mem_Iic.mpr (Nat.zero_le n), by simp [randomWalkPartialSum]⟩
  · simp [allTimeSup, fun k => ENNReal.ofReal_of_nonpos (hs k)]

example : allTimeSup (fun _ _ => 1) () = ∞ := by
  simp [allTimeSup, randomWalkPartialSum, ENNReal.iSup_natCast]

-- Telescoping gives Sₙ = 1 − 2⁻ⁿ. Every finite maximum falls strictly short of the limit.
example :
    let X : ℕ → Unit → ℝ := fun i _ => (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ (i + 1)
    allTimeSup X () = 1 ∧ ∀ n, runningMax X n () < 1 := by
  intro X
  have hs (n : ℕ) : randomWalkPartialSum X n () = 1 - (1 / 2 : ℝ) ^ n := by
    dsimp only [X, randomWalkPartialSum]
    rw [Finset.sum_range_sub' (fun i => (1 / 2 : ℝ) ^ i), pow_zero]
  have hm (n : ℕ) : runningMax X n () = 1 - (1 / 2 : ℝ) ^ n := by
    have h := isGreatest_runningMax X n ()
    obtain ⟨k, hk, heq⟩ := h.1
    apply le_antisymm
    · change randomWalkPartialSum X k () = runningMax X n () at heq
      rw [← heq, hs]
      exact sub_le_sub_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Set.mem_Iic.mp hk)) _
    · rw [← hs]
      exact h.2 ⟨n, Set.self_mem_Iic, rfl⟩
  constructor
  · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine tendsto_nhds_unique (tendsto_runningMax X ()) ?_
    simpa only [hm, sub_zero, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (hc.sub hp)
  · intro n
    rw [hm]
    exact sub_lt_self _ (pow_pos (by norm_num) n)

end MathlibExtTest.Probability.Queueing.WalkMaxima
