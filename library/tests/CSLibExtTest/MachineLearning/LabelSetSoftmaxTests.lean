/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LabelSetSoftmax
import Mathlib.Tactic.NormNum

/-!
# Tests for softmax losses over sets of right labels

* For the right labels $\{A\}$ with probability $2/5$ and $\{B, C, D\}$ with probability $3/5$,
  every law with positive weights of least split loss gives $A$ more weight than $B$, although
  $P(A \in Y) = 2/5 < 3/5 = P(B \in Y)$.
* For the same labels, every law with positive weights of least summed loss gives $B$ more weight
  than $A$.
* When every set of right labels of positive probability has $2$ elements and every label is right
  with positive probability, a law with positive weights of least split loss also has the least
  summed loss.

All three examples assume a strictly positive normalized model law $q$ minimizing the split or
summed loss specified above. The first two also assume the displayed set law. The third assumes a
nonnegative normalized set law with zero empty-set weight, nonzero-weight sets of size $2$, positive
marginals, and a strictly positive normalized comparison law $q'$.
-/

namespace CSLibExtTest.MachineLearning.LabelSetSoftmax

open Finset Cslib.MachineLearning.LabelSetSoftmax

/-- For the right labels $\{A\}$ with probability $2/5$ and $\{B, C, D\}$ with probability $3/5$,
every law with positive weights of least split loss gives $A$ more weight than $B$, although $B$
is more often right. -/
example {w : Finset (Fin 4) → ℝ}
    (hw : ∀ s, w s = if s = {0} then 2 / 5 else if s = {1, 2, 3} then 3 / 5 else 0)
    {q : Fin 4 → ℝ} (hq : ∀ k, 0 < q k) (hq1 : ∑ k, q k = 1)
    (hmin : ∀ q' : Fin 4 → ℝ, (∀ k, 0 < q' k) → ∑ k, q' k = 1 → splitLoss w q ≤ splitLoss w q') :
    q 1 < q 0 ∧ (∑ s, if 0 ∈ s then w s else 0) < ∑ s, if 1 ∈ s then w s else 0 := by
  obtain ⟨hp, -, hsplit⟩ := reversal hw
  have h := hsplit q hq hq1
  have hq' : q = ![2 / 5, 1 / 5, 1 / 5, 1 / 5] :=
    h.2.1 (le_antisymm (hmin _ (by intro k; fin_cases k <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num)) h.1)
  refine ⟨?_, ?_⟩
  · rw [hq']
    norm_num
  · rw [hp 0, hp 1]
    norm_num

/-- For the right labels $\{A\}$ with probability $2/5$ and $\{B, C, D\}$ with probability $3/5$,
every law with positive weights of least summed loss gives $B$ more weight than $A$. -/
example {w : Finset (Fin 4) → ℝ}
    (hw : ∀ s, w s = if s = {0} then 2 / 5 else if s = {1, 2, 3} then 3 / 5 else 0)
    {q : Fin 4 → ℝ} (hq : ∀ k, 0 < q k) (hq1 : ∑ k, q k = 1)
    (hmin : ∀ q' : Fin 4 → ℝ, (∀ k, 0 < q' k) → ∑ k, q' k = 1 →
      summedLoss w q ≤ summedLoss w q') :
    q 0 < q 1 := by
  obtain ⟨-, hsum, -⟩ := reversal hw
  have h := hsum q hq hq1
  have hq' : q = ![2 / 11, 3 / 11, 3 / 11, 3 / 11] :=
    h.2.1 (le_antisymm (hmin _ (by intro k; fin_cases k <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num)) h.1)
  rw [hq']
  norm_num

/-- When every set of right labels of positive probability has $2$ elements and every label is
right with positive probability, a law with positive weights of least split loss also has the
least summed loss. -/
example {L : Type*} [Fintype L] [DecidableEq L] {w : Finset L → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s = 1) (hw0 : w ∅ = 0) (h2 : ∀ s, w s ≠ 0 → s.card = 2)
    (hp : ∀ k, 0 < ∑ s, if k ∈ s then w s else 0) {q : L → ℝ} (hq : ∀ k, 0 < q k)
    (hq1 : ∑ k, q k = 1)
    (hmin : ∀ q' : L → ℝ, (∀ k, 0 < q' k) → ∑ k, q' k = 1 → splitLoss w q ≤ splitLoss w q')
    {q' : L → ℝ} (hq' : ∀ k, 0 < q' k) (hq'1 : ∑ k, q' k = 1) :
    summedLoss w q ≤ summedLoss w q' := by
  obtain ⟨ht1, hle, heq⟩ := splitLoss_min hw hw1 hw0 hp hq hq1
  -- `q` is the split minimizer, which is the summed minimizer
  have hpos : ∀ k, 0 < ∑ s, if k ∈ s then w s / s.card else (0 : ℝ) := by
    intro k
    rw [congrFun (split_eq_summed_of_card hw1 hw0 h2) k]
    have hS : 0 < ∑ j, ∑ s, if j ∈ s then w s else (0 : ℝ) := by
      have : Nonempty L := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hq1
      exact sum_pos (fun j _ => hp j) univ_nonempty
    exact div_pos (hp k) hS
  have hqt : q = fun k => ∑ s, if k ∈ s then w s / s.card else 0 :=
    heq.1 (le_antisymm (hmin _ hpos ht1) hle)
  rw [hqt, split_eq_summed_of_card hw1 hw0 h2]
  exact (summedLoss_min hp hq' hq'1).1

end CSLibExtTest.MachineLearning.LabelSetSoftmax
