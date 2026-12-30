/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.SoftmaxBottleneck
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Tests for the softmax bottleneck

* With two contexts and three tokens, the table in which each context gives its own token the
  probability $1/2$ and the other two $1/4$ each is the output of no softmax layer without bias of
  width $1$.
* Every table with positive entries over three contexts and three tokens is the output of a softmax
  layer without bias of width $2$.
* A softmax layer without bias of width $0$ has log-probabilities of rank at most $1$.

The second example assumes a table with positive entries and rows summing to $1$; the others have no
hypothesis. -/

namespace CSLibExtTest.MachineLearning.SoftmaxBottleneck

open Cslib.MachineLearning.SoftmaxBottleneck Matrix Real

-- The table of the first example.
private noncomputable def table : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / 2, 1 / 4, 1 / 4; 1 / 4, 1 / 2, 1 / 4]

-- `log 4 = 2 log 2`.
private lemma log_sq_two : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num

/-- With two contexts and three tokens, the table in which each context gives its own token the
probability $1/2$ and the other two $1/4$ each is the output of no softmax layer without bias of
width $1$. -/
example : ¬ ∃ (H : Matrix (Fin 2) (Fin 1) ℝ) (E : Matrix (Fin 3) (Fin 1) ℝ),
    softmaxLayer H E = table := by
  have hpos : ∀ c w, 0 < table c w := by
    intro c w; fin_cases c <;> fin_cases w <;> norm_num [table]
  have hsum : ∀ c, ∑ w, table c w = 1 := by
    intro c; fin_cases c <;> simp [table, Fin.sum_univ_three] <;> norm_num
  rw [exists_softmaxLayer_eq_iff 1 hpos hsum 2]
  intro h
  have hsub : (Matrix.of fun c w => log (table c w) - log (table c 2)).submatrix id
      (Fin.castSucc : Fin 2 → Fin 3) = diagonal fun _ => log 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [table] <;> linarith [log_sq_two]
  have hlog : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have h2 := rank_submatrix_le (Matrix.of fun c w => log (table c w) - log (table c 2)) id
    (Fin.castSucc : Fin 2 → Fin 3)
  rw [hsub, rank_diagonal] at h2
  simp [hlog] at h2
  omega

/-- Every table with positive entries over three contexts and three tokens is the output of a
softmax layer without bias of width $2$. -/
example (P : Matrix (Fin 3) (Fin 3) ℝ) (hpos : ∀ c w, 0 < P c w) (hsum : ∀ c, ∑ w, P c w = 1) :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (E : Matrix (Fin 3) (Fin 2) ℝ), softmaxLayer H E = P :=
  exists_softmaxLayer_eq_of_min_le (by simp) hpos hsum

/-- A softmax layer without bias of width $0$ has log-probabilities of rank at most $1$. -/
example (H : Matrix (Fin 4) (Fin 0) ℝ) (E : Matrix (Fin 5) (Fin 0) ℝ) :
    (Matrix.of fun c w => log (softmaxLayer H E c w)).rank ≤ 1 :=
  rank_log_softmaxLayer_le H E

end CSLibExtTest.MachineLearning.SoftmaxBottleneck
