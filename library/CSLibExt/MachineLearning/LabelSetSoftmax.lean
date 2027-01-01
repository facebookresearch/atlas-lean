/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
import MathlibExt.InformationTheory.LossPerToken
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Splitting a softmax target over several right labels can reverse their order

An example has a random nonempty set $Y$ of right labels in a finite set of labels (the tags of an
image, the right answers of a question), and a model gives a law $q$ on the labels, with $q_k > 0$
for every label $k$. Write $p_k = P(k \in Y)$. Two losses train $q$ on $Y$: the summed loss
$E\left[\sum_{k \in Y} -\log q_k\right]$, and the split loss
$E\left[\sum_{k \in Y} -\log q_k / |Y|\right]$, whose target puts the weight $1/|Y|$ on each right
label. When every label is right with positive probability, the summed loss has the unique minimizer
$p_k / \sum_j p_j$, which ranks the labels by $p$, and the split loss has the unique minimizer
$t_k = E[\mathbf 1\{k \in Y\}/|Y|]$, which can rank them otherwise: for $Y = \{A\}$ with probability
$2/5$ and $Y = \{B, C, D\}$ with probability $3/5$, it puts $A$ first, although $A$ is right with
probability $2/5$ and $B$ with probability $3/5$. When every label is right with positive
probability and all sets of right labels have the same size, the two minimizers agree.

* `summedLoss`, `splitLoss`: the two losses.
* `summedLoss_min`, `splitLoss_min`: their unique minimizers over the laws with positive weights,
  $p / \sum_j p_j$ and $t$, when every label is right with positive probability.
* `reversal`: for the law above on four labels, the two minimizers are $(2/11, 3/11, 3/11, 3/11)$
  and $(2/5, 1/5, 1/5, 1/5)$, and $p = (2/5, 3/5, 3/5, 3/5)$.
* `split_eq_summed_of_card`: when every set of right labels of positive probability has $m$
  elements, $t = p / \sum_j p_j$.

## References

* A. K. Menon, A. S. Rawat, S. J. Reddi and S. Kumar, *Multilabel reductions: what is my loss
  optimising?*, NeurIPS 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.LabelSetSoftmax

open Real Finset MathlibExt.InformationTheory.LossPerToken

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **The summed loss.** For a probability law $w$ of the set $Y$ of right labels on subsets of a
finite label set, and a strictly positive law $q$ on the labels, the summed
loss is $\sum_s w(s) \sum_{k \in s} -\log q_k = E\left[\sum_{k \in Y} -\log q_k\right]$.

Source: in substance, the reduction that sums the softmax losses of the right labels in
A. K. Menon, A. S. Rawat, S. J. Reddi and S. Kumar, *Multilabel reductions: what is my loss
optimising?*, NeurIPS 2019; written here as notation. -/
noncomputable def summedLoss (w : Finset L → ℝ) (q : L → ℝ) : ℝ :=
  ∑ s, w s * ∑ k ∈ s, -log (q k)

/-- **The split loss.** For a probability law $w$ of a nonempty set $Y$ of right labels on subsets
of a finite label set, and a strictly positive law $q$ on the labels, the split
loss is $\sum_s w(s) \sum_{k \in s} -\log q_k / |s| = E\left[\sum_{k \in Y} -\log q_k/|Y|\right]$:
the target puts the weight $1/|Y|$ on each right label.

Source: in substance, the normalized reduction in A. K. Menon, A. S. Rawat, S. J. Reddi and
S. Kumar, *Multilabel reductions: what is my loss optimising?*, NeurIPS 2019; written here as
notation. -/
noncomputable def splitLoss (w : Finset L → ℝ) (q : L → ℝ) : ℝ :=
  ∑ s, w s * ∑ k ∈ s, -log (q k) / s.card

-- an expectation over the sets of a sum over their elements is a sum over the labels
private lemma sum_mul_sum_mem (w : Finset L → ℝ) (f : Finset L → L → ℝ) :
    ∑ s, w s * ∑ k ∈ s, f s k = ∑ k, ∑ s, if k ∈ s then w s * f s k else 0 := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum, ← sum_filter]
  exact sum_congr (by ext k; simp) fun _ _ => rfl

-- the summed loss is the cross-entropy against the marginals
private lemma summedLoss_eq (w : Finset L → ℝ) (q : L → ℝ) :
    summedLoss w q = ∑ k, (∑ s, if k ∈ s then w s else 0) * -log (q k) := by
  rw [summedLoss, sum_mul_sum_mem w fun _ k => -log (q k)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

-- the split loss is the cross-entropy against the split weights
private lemma splitLoss_eq (w : Finset L → ℝ) (q : L → ℝ) :
    splitLoss w q = ∑ k, (∑ s, if k ∈ s then w s / s.card else 0) * -log (q k) := by
  rw [splitLoss, sum_mul_sum_mem w fun s k => -log (q k) / s.card]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

omit [DecidableEq L] in
-- Gibbs' inequality as a cross-entropy, from the weighted log-loss with unit weights:
-- `c / ∑ c` is the unique minimizer.
private lemma gibbs {c q : L → ℝ} (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 < q k) (hq1 : ∑ k, q k = 1) :
    ∑ k, c k * -log (c k / ∑ j, c j) ≤ ∑ k, c k * -log (q k) ∧
      (∑ k, c k * -log (q k) = ∑ k, c k * -log (c k / ∑ j, c j) ↔
        q = fun k => c k / ∑ j, c j) := by
  have : Nonempty L := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  have hpos : 0 < ∑ k, c k := sum_pos (fun k _ => hc k) univ_nonempty
  obtain ⟨hgap, hkl, heq⟩ := (weightedLogLoss_spec (fun k => (hc k).le) hpos
    (fun _ : L => one_pos)).2.2 q ⟨fun k => (hq k).le, hq1⟩ fun k _ => hq k
  have ht : tilt c (fun _ => 1) = fun k => c k / ∑ j, c j := funext fun k => by simp [tilt]
  simp only [ht, weightedLogLoss, mul_one] at hgap hkl heq
  exact ⟨sub_nonneg.1 (hgap ▸ mul_nonneg hpos.le hkl), heq⟩

/-- **For real weights on subsets of a nonempty finite label set with positive marginal sums $p_k$,
the summed loss has the unique minimizer $p/\sum_j p_j$ among strictly positive probability laws.**
Let $w$ be weights on the subsets of a nonempty finite set of labels, for instance the law of a
random set $Y$ of right labels, such that $p_k = \sum_{s \ni k} w(s) > 0$ for every label $k$. Then
for every law $q$ on the labels with $q_k > 0$ for every $k$, the summed loss of $q$ is at least
that of $p / \sum_j p_j$, with equality exactly when $q = p / \sum_j p_j$. Laws with a zero weight
are left out: their loss would contain $\log 0$.

Source: in substance, the reduction and its minimizer for a law of the set of right labels are in A.
K. Menon, A. S. Rawat, S. J. Reddi and S. Kumar, *Multilabel reductions: what is my loss
optimising?*, NeurIPS 2019. Derived here: the statement for real weights, from Gibbs' inequality. -/
theorem summedLoss_min {w : Finset L → ℝ} (hp : ∀ k, 0 < ∑ s, if k ∈ s then w s else 0)
    {q : L → ℝ} (hq : ∀ k, 0 < q k) (hq1 : ∑ k, q k = 1) :
    let t := fun k => (∑ s, if k ∈ s then w s else 0) /
      ∑ j, ∑ s, if j ∈ s then w s else (0 : ℝ)
    summedLoss w t ≤ summedLoss w q ∧ (summedLoss w q = summedLoss w t ↔ q = t) := by
  intro t
  simp only [summedLoss_eq]
  exact gibbs hp hq hq1

/-- **For a random nonempty subset $Y$ of a finite label set with every label right with positive
probability, the split loss has the unique minimizer $t_k=E[\mathbf1\{k\in Y\}/|Y|]$ among strictly
positive probability laws.** Let $Y$ be a random nonempty set of right labels in a finite set, with
law $w \ge 0$ on the subsets, $\sum_s w(s) = 1$ and $w(\emptyset) = 0$, such that
$P(k \in Y) = \sum_{s \ni k} w(s) > 0$ for every label $k$, and let $t_k = \sum_{s \ni k} w(s)/|s|$.
Then $t$ is a law, and for every law $q$ on the labels with $q_k > 0$ for every $k$, the split loss
of $q$ is at least that of $t$, with equality exactly when $q = t$.

Source: in substance, the reduction and its minimizer are in A. K. Menon, A. S. Rawat, S. J. Reddi
and S. Kumar, *Multilabel reductions: what is my loss optimising?*, NeurIPS 2019. Derived here: this
statement, from Gibbs' inequality. -/
theorem splitLoss_min {w : Finset L → ℝ} (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (hw0 : w ∅ = 0) (hp : ∀ k, 0 < ∑ s, if k ∈ s then w s else 0)
    {q : L → ℝ} (hq : ∀ k, 0 < q k) (hq1 : ∑ k, q k = 1) :
    let t := fun k => ∑ s, if k ∈ s then w s / s.card else 0
    ∑ k, t k = 1 ∧ splitLoss w t ≤ splitLoss w q ∧ (splitLoss w q = splitLoss w t ↔ q = t) := by
  intro t
  -- the split weights sum to `1`
  have ht1 : ∑ k, t k = 1 := by
    have h := sum_mul_sum_mem w fun s _ => 1 / (s.card : ℝ)
    simp only [mul_one_div] at h
    rw [← hw1, show ∑ k, t k = ∑ k, ∑ s, if k ∈ s then w s / s.card else 0 from rfl, ← h]
    refine sum_congr rfl fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [hw0]
    · have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
      rw [sum_const, nsmul_eq_mul]
      field_simp
  -- the split weights are positive
  have ht0 : ∀ k, 0 < t k := by
    intro k
    obtain ⟨s, -, hs⟩ := exists_lt_of_sum_lt (s := univ)
      (f := fun _ => (0 : ℝ)) (g := fun s => if k ∈ s then w s else 0) (by simpa using hp k)
    have hks : k ∈ s := by by_contra h; simp [h] at hs
    simp only [hks, ite_true] at hs
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun s => if k ∈ s then w s / s.card else 0)
      (fun s' _ => by split_ifs <;> [exact div_nonneg (hw s') (Nat.cast_nonneg _); exact le_rfl])
      (mem_univ s))
    simp only [hks, ite_true]
    exact div_pos hs (Nat.cast_pos.2 (card_pos.2 ⟨k, hks⟩))
  have h := gibbs ht0 hq hq1
  simp only [ht1, div_one] at h
  simp only [splitLoss_eq]
  exact ⟨ht1, h⟩

-- the law of the example: `{A}` with probability `2/5`, `{B, C, D}` with probability `3/5`
private lemma example_sums {w : Finset (Fin 4) → ℝ}
    (hw : ∀ s, w s = if s = {0} then 2 / 5 else if s = {1, 2, 3} then 3 / 5 else 0)
    (f : Finset (Fin 4) → ℝ) (k : Fin 4) :
    (∑ s, if k ∈ s then w s * f s else 0) =
      (if k = 0 then 2 / 5 * f {0} else 0) + (if k ≠ 0 then 3 / 5 * f {1, 2, 3} else 0) := by
  rw [Fintype.sum_eq_add {0} {1, 2, 3} (by decide)]
  · simp only [hw, mem_singleton, ite_true]
    have h1 : ({1, 2, 3} : Finset (Fin 4)) ≠ {0} := by decide
    fin_cases k <;> simp [h1]
  · intro s ⟨h0, h1⟩
    simp [hw, h0, h1]

/-- **For four labels with $Y=\{A\}$ with probability $2/5$ and $Y=\{B,C,D\}$ with probability
$3/5$, the strictly positive-law split minimizer puts $A$ first although $B$ is more often right.**
On the labels $A, B, C, D$ (in Lean $0, 1, 2, 3$), let $Y = \{A\}$ with probability $2/5$ and
$Y = \{B, C, D\}$ with probability $3/5$. Then $P(A \in Y) = 2/5$ and
$P(B \in Y) = P(C \in Y) = P(D \in Y) = 3/5$; among the laws $q$ with positive weights, the summed
loss has the unique minimizer $(2/11, 3/11, 3/11, 3/11)$, and the split loss has the unique
minimizer $(2/5, 1/5, 1/5, 1/5)$.

Source: the two minimizers are in substance those of A. K. Menon, A. S. Rawat, S. J. Reddi and S.
Kumar, *Multilabel reductions: what is my loss optimising?*, NeurIPS 2019. Derived here: the values
for these four labels. -/
theorem reversal {w : Finset (Fin 4) → ℝ}
    (hw : ∀ s, w s = if s = {0} then 2 / 5 else if s = {1, 2, 3} then 3 / 5 else 0) :
    (∀ k, (∑ s, if k ∈ s then w s else 0) = if k = 0 then 2 / 5 else 3 / 5) ∧
    (∀ q : Fin 4 → ℝ, (∀ k, 0 < q k) → ∑ k, q k = 1 →
      summedLoss w ![2 / 11, 3 / 11, 3 / 11, 3 / 11] ≤ summedLoss w q ∧
      (summedLoss w q = summedLoss w ![2 / 11, 3 / 11, 3 / 11, 3 / 11] ↔
        q = ![2 / 11, 3 / 11, 3 / 11, 3 / 11])) ∧
    (∀ q : Fin 4 → ℝ, (∀ k, 0 < q k) → ∑ k, q k = 1 →
      splitLoss w ![2 / 5, 1 / 5, 1 / 5, 1 / 5] ≤ splitLoss w q ∧
      (splitLoss w q = splitLoss w ![2 / 5, 1 / 5, 1 / 5, 1 / 5] ↔
        q = ![2 / 5, 1 / 5, 1 / 5, 1 / 5])) := by
  have hp : ∀ k, (∑ s, if k ∈ s then w s else 0) = if k = 0 then 2 / 5 else 3 / 5 := by
    intro k
    have := example_sums hw (fun _ => 1) k
    simp only [mul_one] at this
    rw [this]
    fin_cases k <;> simp
  have ht : ∀ k, (∑ s, if k ∈ s then w s / s.card else 0) = if k = 0 then 2 / 5 else 1 / 5 := by
    intro k
    have := example_sums hw (fun s => 1 / (s.card : ℝ)) k
    simp only [mul_one_div] at this
    rw [this]
    fin_cases k <;> norm_num [Finset.card_insert_of_notMem]
  have hsum : ∑ j : Fin 4, (if j = 0 then (2 / 5 : ℝ) else 3 / 5) = 11 / 5 := by
    simp [Fin.sum_univ_four]
    norm_num
  have hpos : ∀ k, 0 < ∑ s, if k ∈ s then w s else (0 : ℝ) := fun k => by
    rw [hp k]; split_ifs <;> norm_num
  have hw0 : ∀ s, 0 ≤ w s := fun s => by rw [hw s]; split_ifs <;> norm_num
  have h10 : ({1, 2, 3} : Finset (Fin 4)) ≠ {0} := by decide
  have hw1 : ∑ s, w s = 1 := by
    rw [Fintype.sum_eq_add {0} {1, 2, 3} (by decide) fun s ⟨h0, h1⟩ => by simp [hw, h0, h1]]
    simp only [hw, h10]
    norm_num
  have hwe : w ∅ = 0 := by
    simp [hw, show (∅ : Finset (Fin 4)) ≠ {0} by decide,
      show (∅ : Finset (Fin 4)) ≠ {1, 2, 3} by decide]
  refine ⟨hp, fun q hq hq1 => ?_, fun q hq hq1 => ?_⟩
  · have h := summedLoss_min hpos hq hq1
    have he : (fun k => (∑ s, if k ∈ s then w s else 0) /
        ∑ j, ∑ s, if j ∈ s then w s else (0 : ℝ)) = ![2 / 11, 3 / 11, 3 / 11, 3 / 11] := by
      funext k
      simp only [hp, hsum]
      fin_cases k <;> norm_num
    simp only [he] at h
    exact h
  · have h := (splitLoss_min hw0 hw1 hwe hpos hq hq1).2
    have he : (fun k => ∑ s, if k ∈ s then w s / s.card else (0 : ℝ)) =
        ![2 / 5, 1 / 5, 1 / 5, 1 / 5] := by
      funext k
      rw [ht k]
      fin_cases k <;> norm_num
    simp only [he] at h
    exact h

/-- **For a finite label set and real subset weights of total one with zero empty-set weight,
supported on sets of a fixed size, the split weights equal the normalized marginal weights.** Let
$w$ be weights on the subsets of a finite set of labels with $\sum_s w(s) = 1$ and
$w(\emptyset) = 0$, for instance the law of a random nonempty set $Y$ of right labels, and let
$|s| = m$ for every set $s$ with $w(s) \ne 0$. Then $t_k = \sum_{s \ni k} w(s)/|s|$ equals
$p_k / \sum_j p_j$, where $p_k = \sum_{s \ni k} w(s)$.

Source: in substance, the case of a law of the set of right labels follows from the reductions of A.
K. Menon, A. S. Rawat, S. J. Reddi and S. Kumar, *Multilabel reductions: what is my loss
optimising?*, NeurIPS 2019. Derived here: the identity for real weights. -/
theorem split_eq_summed_of_card {w : Finset L → ℝ} (hw1 : ∑ s, w s = 1) (hw0 : w ∅ = 0) {m : ℕ}
    (hm : ∀ s, w s ≠ 0 → s.card = m) :
    (fun k => ∑ s, if k ∈ s then w s / s.card else 0) =
      fun k => (∑ s, if k ∈ s then w s else 0) / ∑ j, ∑ s, if j ∈ s then w s else (0 : ℝ) := by
  -- the weighted sum of the set sizes is `m`
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    have : ∀ s, w s = 0 := fun s => by
      by_contra hs
      have := hm s hs
      rw [Nat.cast_eq_zero] at h
      rw [h, card_eq_zero] at this
      exact hs (this ▸ hw0)
    simp [this] at hw1
  have hmean : ∑ j, ∑ s, (if j ∈ s then w s else (0 : ℝ)) = m := by
    have h := sum_mul_sum_mem w fun _ _ => (1 : ℝ)
    simp only [mul_one] at h
    rw [← h]
    calc ∑ s, w s * ∑ k ∈ s, (1 : ℝ) = ∑ s, w s * m := sum_congr rfl fun s _ => by
          rw [sum_const, nsmul_eq_mul, mul_one]
          by_cases hs : w s = 0
          · simp [hs]
          · rw [hm s hs]
      _ = m := by rw [← sum_mul, hw1, one_mul]
  funext k
  rw [hmean, sum_div]
  refine sum_congr rfl fun s _ => ?_
  split_ifs
  · by_cases hs : w s = 0
    · simp [hs]
    · rw [hm s hs]
  · simp

end Cslib.MachineLearning.LabelSetSoftmax
