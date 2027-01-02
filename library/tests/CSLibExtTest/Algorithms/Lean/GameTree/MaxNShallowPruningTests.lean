/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.MaxNShallowPruning
import Mathlib.Tactic.NormNum

/-!
# Tests for shallow pruning in max^n search

* Shallow pruning skips a leaf: player $0$ chooses between the leaf $(6, 1, 2)$ and a node of
  player $1$ over the leaves $(0, 5, 4)$ and $(1, 3, 5)$, with $S = 10$. Once player $1$ has $5$,
  player $0$ can get at most $10 - 5 < 6$ there, so the second leaf is skipped: $2$ of the $3$
  leaves are read, and the result $(6, 1, 2)$ is a backward-induction outcome.
* One player: there is no pair, nothing is cut and every leaf is read.
* The counterexample: deep pruning returns a vector different from the outcome of every
  backward-induction profile, while shallow pruning returns such an outcome.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.MaxNShallowPruning

open MathlibExt.GameTheory MathlibExt.GameTheory.PerfectInfoGame
open Cslib.Algorithms.Lean.MaxNShallowPruning

-- A tree for three players on which shallow pruning skips a leaf.
private noncomputable def saving : PerfectInfoGame (Fin 3) :=
  .node 0 ![.leaf ![6, 1, 2], .node 1 ![.leaf ![0, 5, 4], .leaf ![1, 3, 5]]]

-- The condition holds with S = 10, and shallow pruning reads 2 of the 3 leaves.
example : PairBound 10 saving ∧ leafCount saving = 3 ∧
    shallowSearch 10 saving = (![6, 1, 2], 2) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [saving, PairBound, Fin.forall_fin_succ]
  · simp [saving, leafCount, Fin.sum_univ_succ]
  · simp [shallowSearch, saving, search, scanChildren, Cuts]
    norm_num

-- The result of shallow pruning on this tree is a backward-induction outcome.
example : ∃ σ : Profile saving, σ.IsBackwardInduction ∧ σ.outcome = ![6, 1, 2] := by
  have h : PairBound 10 saving := by norm_num [saving, PairBound, Fin.forall_fin_succ]
  obtain ⟨σ, hσ, he⟩ := exists_isBackwardInduction_shallowSearch h
  refine ⟨σ, hσ, he.trans ?_⟩
  simp [shallowSearch, saving, search, scanChildren, Cuts]
  norm_num

-- A tree for one player.
private noncomputable def solo : PerfectInfoGame (Fin 1) :=
  .node 0 ![.leaf ![3], .leaf ![5], .leaf ![4]]

-- For one player the condition holds for every S, nothing is cut and every leaf is read.
example (S : ℝ) : PairBound S solo ∧ shallowSearch S solo = (![5], 3) := by
  refine ⟨?_, ?_⟩
  · simp [solo, PairBound, Fin.forall_fin_succ]
  · simp [shallowSearch, solo, search, scanChildren, Cuts]
    norm_num

-- Deep pruning returns a vector different from every backward-induction outcome.
example : ∀ σ : Profile counterTree, σ.IsBackwardInduction →
    σ.outcome ≠ (deepSearch 10 counterTree).1 ∧ σ.outcome = (shallowSearch 10 counterTree).1 := by
  obtain ⟨hd, hs, hbi⟩ := deepSearch_counterTree
  intro σ hσ
  rw [hd, hs, hbi σ hσ]
  refine ⟨fun h => ?_, rfl⟩
  have := congrFun h 0
  norm_num at this

end CSLibExtTest.Algorithms.Lean.GameTree.MaxNShallowPruning
