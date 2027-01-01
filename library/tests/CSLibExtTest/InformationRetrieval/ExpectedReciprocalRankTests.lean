/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.ExpectedReciprocalRank
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected reciprocal rank

* Two documents with satisfaction probabilities $1$ and $1/2$: expected reciprocal rank $1$ in this
  order and $3/4$ in the other.
* Three documents of probability $1/2$ each: expected reciprocal rank $2/3$, and the reader stops
  with probability $7/8$.
* Documents that never satisfy the reader: expected reciprocal rank $0$.
* For the probabilities $3/4$, $1/2$ and $1/4$, no order of the 3 documents exceeds $79/96$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.InformationRetrieval.ExpectedReciprocalRank

open Cslib.InformationRetrieval Cslib.MachineLearning.Bandit.CascadingLists

/-- Two documents with satisfaction probabilities $1$ and $1/2$: expected reciprocal rank $1$ in
this order and $3/4$ in the other. -/
example : expectedReciprocalRank id ![(1 : ℝ), 1 / 2] = 1 ∧
    expectedReciprocalRank id ![(1 / 2 : ℝ), 1] = 3 / 4 := by
  simp [expectedReciprocalRank, examined, Fin.sum_univ_succ, Finset.prod_filter, Fin.prod_univ_succ]
  norm_num

/-- Three documents of probability $1/2$ each: expected reciprocal rank $2/3$, and the reader stops
with probability $7/8$. -/
example : expectedReciprocalRank (fun _ : Fin 3 => (1 / 2 : ℝ)) id = 2 / 3 ∧
    success (fun _ : Fin 3 => (1 / 2 : ℝ)) id = 7 / 8 := by
  simp only [expectedReciprocalRank, examined, success, Fin.sum_univ_succ, Finset.prod_filter,
    Fin.prod_univ_succ]
  norm_num [Fin.lt_def]

/-- Documents that never satisfy the reader: expected reciprocal rank $0$. -/
example (n : ℕ) : expectedReciprocalRank (fun _ : Fin n => (0 : ℝ)) id = 0 := by
  simp [expectedReciprocalRank]

/-- For the probabilities $3/4$, $1/2$ and $1/4$, no order of the 3 documents exceeds $79/96$. -/
example (τ : Equiv.Perm (Fin 3)) :
    expectedReciprocalRank id (![(3 / 4 : ℝ), 1 / 2, 1 / 4] ∘ τ) ≤ 79 / 96 := by
  have h := expectedReciprocalRank_comp_perm_le (w := id) (A := ![(3 / 4 : ℝ), 1 / 2, 1 / 4])
    (fun p => by fin_cases p <;> norm_num) (by
      intro a b
      fin_cases a <;> fin_cases b <;> norm_num [Fin.le_def]) τ
  have e : expectedReciprocalRank id ![(3 / 4 : ℝ), 1 / 2, 1 / 4] = 79 / 96 := by
    simp [expectedReciprocalRank, examined, Fin.sum_univ_succ, Finset.prod_filter,
      Fin.prod_univ_succ]
    norm_num
  exact e ▸ h

end CSLibExtTest.InformationRetrieval.ExpectedReciprocalRank
