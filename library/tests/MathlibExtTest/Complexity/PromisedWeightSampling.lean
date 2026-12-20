/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PromisedWeightSampling
import Mathlib.Tactic

namespace PromisedWeightSamplingTest
open Complexity.PromisedWeightSampling Finset
open scoped BigOperators

-- On the word 100, two independent probes give five wrong (tie or high) tapes out of nine.
-- This is not the error of a classifier given two independent *prefix* bits of a fixed word.
example : (univ.filter fun j : Fin 2 → Fin 3 ↦
    vote univ (fun i ↦ decide (j i = 0)) = true).card = 5 := by decide +kernel

-- A tie goes to one: one heavy coordinate and one light coordinate do not vote low.
example : vote univ (fun i : Fin 2 ↦ decide (i = 0)) = true := by decide

-- Arbitrarily long fixed-prefix classifiers fail on some low words, despite their iid bound.
example (s : ℕ) : ∃ w : Fin (3*s) → Bool, 3*(univ.filter (w ·)).card ≤ 3*s ∧
    vote (univ.map (Fin.castLEEmb (show s ≤ 3*s by omega))) w = true :=
  bad_prefix (le_refl (3*s))

end PromisedWeightSamplingTest
