/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.FreshCoinLowerBounds
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Streaming

-- Even on a one-symbol alphabet, neither the position nor fresh randomness replaces a bit of
-- memory.
example (C : Type) [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm (Fin 1) C 0) :
    ¬ ∀ l : List (Fin 1), l ≠ [] → l.length ≤ 2 →
      A.failProb (fun l y => |y - maxFreq l| < (maxFreq l : ℝ) / 3) l < 1 / 4 := by
  intro h
  obtain ⟨c, hc, bound⟩ :=
    freshCoin_space_lower_bound_maxFreq (1 / 4) (by norm_num) (by norm_num)
  have := bound 1 0 C A (by simpa using h)
  exact hc.not_ge (by simpa using this)

example (C : Type) [Fintype C] [Nonempty C] (A : FreshCoinAlgorithm (Fin 1) C 0) :
    ¬ ∀ l : List (Fin 1), l.length ≤ 1 →
      A.failProb (fun l z => |z - freqMoment 6 l| ≤ 0.1 * (freqMoment 6 l : ℝ)) l < 1 / 3 := by
  intro hA
  obtain ⟨c, hc, h⟩ := freshCoin_space_lower_bound_freqMoment 6 (by decide) (1 / 3)
    (by norm_num) (by norm_num)
  have bound := h 1 0 C A hA
  exact hc.not_ge (by simpa using bound)
