/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SerialParallelEpistasis
import Mathlib.Tactic.NormNum

open WantedExt.Biology.SerialParallelEpistasisWanted

-- With no internal vertices the second edge, outside the module, leaves the rate unchanged.
example (k : Fin 3 → Fin 3 → ℝ) (d : ℝ × ℝ) :
    twoReactionRate k ∅ 0 1 s(0, 1) s(1, 2) d = k 0 1 * (1 + d.1) := by
  simp [twoReactionRate, WantedExt.Biology.EpistasisPropagationWanted.reducedRate,
    mutateRates]

-- Reversing either pair still scales the same reaction.
example (k : ℕ → ℕ → ℝ) (d : ℝ × ℝ) :
    mutateRates k s(0, 1) s(1, 2) d 1 0 = k 1 0 * (1 + d.1) ∧
    mutateRates k s(0, 1) s(1, 2) d 2 1 = k 2 1 * (1 + d.2) ∧
    mutateRates k s(0, 1) s(1, 2) d 0 2 = k 0 2 := by
  norm_num [mutateRates, Sym2.eq_iff]

example (G : SimpleGraph ℕ) : ¬ IsParallel G 0 2 s(0, 1) s(1, 0) := by
  rintro ⟨p, _, _, _, he, hf, _⟩
  exact hf (by rwa [Sym2.eq_swap])

-- A concrete two-step path contains both focal reactions.
example (G : SimpleGraph ℕ) (h : G.Adj 0 1) (k : G.Adj 1 2) :
    IsSerial G 0 2 s(0, 1) s(1, 2) := by
  exact ⟨.cons h (.cons k .nil), by simp [SimpleGraph.Walk.isPath_def], by simp, by simp⟩
