/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.UCTChain
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# UCT on the chain: examples

* One level, `D = 1`: whatever the exploration constant, the first episode does not play the
  best leaf, and the root has recorded total return `0`.
* The usual exploration constant, `4c² = 2`, with `D = 20`: then `C = 800`, and `m = 14`
  satisfies `C (1 + 2 ln C) ≤ 2^14`, so `b 19` is at least the tower of five exponentials
  `exp (exp (exp (exp (exp 1))))`. Such a constant exists: `c = √(1/2)`.
* A small exploration constant, `c = 1/12` with `D = 3`: then `C = 1/4`, `m = 0` works, and `b 2`
  is at least the full tower `exp (exp 1)`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UCTChain

open Cslib.Algorithms.Lean.MarkovDecision.UCT
open scoped NNReal

/-- With `D = 1`, after one episode the best leaf has not been played and the returns recorded at
the root sum to at most `0`. -/
example (c : ℝ≥0) {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) =
      max (2 * b k) (1 + Real.exp ((b k - 1) / (4 * (c : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2))))
    (T : Table ℕ Bool) (hT : T ∈ (episodes (chain 1) c 1 1 0 1).support) :
    (T 0 0 true).count = 0 ∧ ∑ a, (T 0 0 a).total ≤ 0 := by
  have h := (episodes_chain_spec (D := 1) le_rfl c hb0 hb).1 1 (by norm_num [hb0]) T hT
  simpa using h

/-- The usual constant `4c² = 2` with `D = 20`: `C = 800`, and `m = 14` gives a tower of five
exponentials. -/
example (c : ℝ≥0) (hc : (c : ℝ) ^ 2 = 1 / 2) {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) = max (2 * b k) (1 + Real.exp ((b k - 1) / 800))) :
    Real.exp^[5] 1 ≤ b 19 := by
  have hC : 4 * (c : ℝ) ^ 2 * ((20 : ℕ) : ℝ) ^ 2 = 800 := by
    rw [hc]
    norm_num
  have hlog : Real.log 800 < 7 := by
    have h1 : Real.log 800 ≤ Real.log (2 ^ 10) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have hpow : (2 : ℝ) ^ 14 = 16384 := by norm_num
  have hc0 : 0 < c := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h] at hc
    norm_num at hc
  exact (episodes_chain_spec (D := 20) (by norm_num) c hb0 (by rw [hC]; exact hb)).2 14 hc0
    (by rw [hC, hpow]; linarith)

/-- A small constant, `4c² D² = 1/4`: with `m = 0` the bound is the full tower of `D - 1`
exponentials, here for `D = 3`. -/
example (c : ℝ≥0) (hc : (c : ℝ) = 1 / 12) {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) = max (2 * b k) (1 + Real.exp ((b k - 1) / (1 / 4)))) :
    Real.exp (Real.exp 1) ≤ b 2 := by
  have hC : 4 * (c : ℝ) ^ 2 * ((3 : ℕ) : ℝ) ^ 2 = 1 / 4 := by
    rw [hc]
    norm_num
  have hc0 : 0 < c := NNReal.coe_pos.1 (by rw [hc]; norm_num)
  have hlog : Real.log (1 / 4) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  exact (episodes_chain_spec (D := 3) (by norm_num) c hb0 (by rw [hC]; exact hb)).2 0 hc0
    (by rw [hC]; norm_num at hlog ⊢; linarith)

/-- The constant `c = √(1/2)` satisfies `4c² = 2`. -/
example : ((NNReal.sqrt (1 / 2) : ℝ≥0) : ℝ) ^ 2 = 1 / 2 := by
  rw [Real.coe_sqrt, Real.sq_sqrt (by positivity)]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.UCTChain
