/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.BLEU
import Mathlib.Tactic

/-! # Tests for BLEU with one reference

The tokens are the numbers $0, 1, 2$ for "the", "cat", "sat", and the reference is "the cat sat".

* The candidate "the the the" has the unigram precision $1/3$.
* The candidate "sat the cat" has the unigram score $1$, but its score with unigrams and bigrams
  of weights $1/2$ is not $1$: its bigram "sat the" is not in the reference.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.BLEU

open Cslib.MachineLearning.BLEU

-- "the cat sat"
private def r : List ℕ := [0, 1, 2]

/-- The candidate "the the the" has the unigram precision $1/3$. -/
example : precision 1 (List.replicate 3 0) r = 1 / 3 := by
  rw [precision_replicate]
  norm_num [r]

/-- The candidate "sat the cat" has the unigram score $1$. -/
example : bleu 1 (fun _ => 1) [2, 0, 1] r = 1 :=
  (bleu_one_eq_one_iff rfl _ _).2 ⟨by simp, by decide⟩

/-- With unigrams and bigrams of weights $1/2$, the candidate "sat the cat" has a score in
$[0, 1]$ other than $1$. -/
example : bleu 2 (fun _ => 1 / 2) [2, 0, 1] r ∈ Set.Icc 0 1 ∧
    bleu 2 (fun _ => 1 / 2) [2, 0, 1] r ≠ 1 := by
  have hw : ∀ k ∈ Finset.Icc 1 2, (0 : ℝ) < (fun _ => 1 / 2) k := fun _ _ => by norm_num
  have hsum : ∑ k ∈ Finset.Icc 1 2, (fun _ => (1 : ℝ) / 2) k = 1 := by
    simp only [Finset.sum_const, Nat.card_Icc]
    norm_num
  refine ⟨bleu_mem_Icc hw hsum _ _, fun h => ?_⟩
  have := ((bleu_eq_one_iff hw hsum _ _).1 h).2.2 2 (by simp)
  revert this
  decide

end CSLibExtTest.MachineLearning.BLEU
