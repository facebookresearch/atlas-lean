/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Attention.BlockwiseSoftmax
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for softmax attention computed block by block

* the merge of the summaries of the blocks with scores $(1, 2)$ and $(3, 4)$ is the summary of all
  the keys, with the largest score $4$ and the sum $e^{-3} + e^{-2} + e^{-1} + 1$;
* the merge of the summaries of the $4$ keys taken one at a time is again the summary of all the
  keys;
* two steps of the online normalizer are the merges of blocks of one key.

The first two examples use the scores $(1, 2, 3, 4)$ and the values $(1, 0, 0, 1)$. The third uses
three arbitrary real scores. No example assumes a hypothesis.
-/

namespace CSLibExtTest.MachineLearning.BlockwiseAttention

open Real Finset Cslib.MachineLearning Cslib.MachineLearning.BlockwiseAttention

-- the scores and the values
private noncomputable def s : Fin 4 → ℝ := ![1, 2, 3, 4]
private noncomputable def v : Fin 4 → ℝ := ![1, 0, 0, 1]

-- the largest score is `4`
private lemma sup'_s : univ.sup' univ_nonempty s = 4 := by
  apply le_antisymm
  · exact sup'_le _ _ fun j _ => by fin_cases j <;> norm_num [s]
  · exact le_sup' (f := s) (mem_univ 3)

/-- The merge of the summaries of the blocks with scores $(1, 2)$ and $(3, 4)$ is the summary of all
the keys, with the largest score $4$ and the sum $e^{-3} + e^{-2} + e^{-1} + 1$. -/
example : merge (summary s v {0, 1}) (summary s v {2, 3}) = summary s v univ ∧
    (summary s v univ).norm.maxScore = 4 ∧
    (summary s v univ).norm.denom = exp (-3) + exp (-2) + exp (-1) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [summary_union s v (by simp) (by simp) (by decide)]
    congr 1
  · simp [summary, sup'_s]
  · simp only [summary, univ_nonempty, ↓reduceDIte, sup'_s, Fin.sum_univ_four]
    norm_num [s]

/-- The merge of the summaries of the $4$ keys taken one at a time, in any order, is the summary of
all the keys. -/
example : ({1, 2, 3} : Finset (Fin 4)).fold merge (summary s v {0}) (fun j => summary s v {j}) =
    summary s v univ := by
  rw [fold_summary s v (fun j => {j}) 0 (by decide) (fun _ _ => singleton_nonempty _)
    (fun b _ c _ hbc => disjoint_singleton.2 hbc)]
  congr 1

/-- Two steps of the online normalizer are the merges of blocks of one key. -/
example (x : Fin 3 → ℝ) :
    OnlineNormalizer.scan x 2 = mergeNorm (mergeNorm ⟨x 0, 1⟩ ⟨x 1, 1⟩) ⟨x 2, 1⟩ := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, OnlineNormalizer.scan_succ,
    show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, OnlineNormalizer.scan_succ,
    step_eq_mergeNorm, step_eq_mergeNorm]
  rfl

end CSLibExtTest.MachineLearning.BlockwiseAttention
