/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Softmax weights of $n \ge 1$ logits within $\Delta$ of each other, and their two bounds

For $n \ge 1$ logits $z_1, \dots, z_n$ whose largest and smallest values differ by at most $\Delta$,
every softmax weight $e^{z_i} / \sum_j e^{z_j}$ is at most $e^\Delta / (e^\Delta + n - 1)$ and at
least $1 / (1 + (n - 1) e^\Delta)$. An attention head gives each of $n$ tokens the softmax weight of
its score, so when the scores for a query lie within $\Delta$ of each other, no token gets more than
$e^\Delta / (e^\Delta + n - 1)$ of the attention (test).

* `softmax_le_of_forall_sub_le`, `le_softmax_of_forall_sub_le`: for $n \ge 1$ logits within $\Delta$
  of each other, every softmax weight is at most $e^\Delta / (e^\Delta + n - 1)$ and at least
  $1 / (1 + (n - 1) e^\Delta)$.
* `softmax_eq_iff_of_forall_sub_le`, `softmax_eq_lower_iff_of_forall_sub_le`: for $n \ge 1$ logits
  within $\Delta$ of each other, the weight of $z_i$ equals the upper bound if and only if every
  other logit equals $z_i - \Delta$, and the lower bound if and only if every other logit equals
  $z_i + \Delta$; for $n = 1$, or $\Delta = 0$, both sides of each equivalence hold (tests).

**Reading.** For $n \ge 1$ logits within $\Delta$ of each other, a weight of at least $1/2$ at one
of them needs $e^\Delta \ge n - 1$ (test): among $1001$ logits within $\log 1000$ of each other, no
weight exceeds $1/2$, and every weight is at least $1/1000001$ (tests).

## References

* P. Veličković, C. Perivolaropoulos, F. Barbero and R. Pascanu, *softmax is not enough (for sharp
  out-of-distribution)*, preprint, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.Attention

open Real Finset

variable {ι : Type*} [Fintype ι]

-- the softmax weight of `z i`, with the other terms of the sum apart
private lemma softmax_eq_div [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    Real.softmax z i = exp (z i) / (exp (z i) + ∑ j ∈ univ.erase i, exp (z j)) := by
  rw [Real.softmax, add_sum_erase univ (fun j => exp (z j)) (mem_univ i)]

-- the number of logits other than `z i`
private lemma card_erase_eq [DecidableEq ι] (i : ι) :
    (((univ.erase i).card : ℕ) : ℝ) = Fintype.card ι - 1 := by
  rw [Finset.cast_card_erase_of_mem (mem_univ i), card_univ]

-- the upper bound, as an inequality between sums of exponentials
private lemma upper_iff [DecidableEq ι] {z : ι → ℝ} {Δ : ℝ} (i : ι) :
    Real.softmax z i ≤ exp Δ / (exp Δ + (Fintype.card ι - 1)) ↔
      ∑ _j ∈ univ.erase i, exp (z i) ≤ ∑ j ∈ univ.erase i, exp Δ * exp (z j) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hS : 0 < ∑ j ∈ univ.erase i, exp (z j) + exp (z i) := by positivity
  rw [softmax_eq_div, div_le_div_iff₀ (by positivity) (by positivity), sum_const, nsmul_eq_mul,
    card_erase_eq, ← mul_sum]
  constructor <;> intro h <;> nlinarith [exp_pos Δ, exp_pos (z i)]

-- the lower bound, as an inequality between sums of exponentials
private lemma lower_iff [DecidableEq ι] {z : ι → ℝ} {Δ : ℝ} (i : ι) :
    1 / (1 + (Fintype.card ι - 1) * exp Δ) ≤ Real.softmax z i ↔
      ∑ j ∈ univ.erase i, exp (z j) ≤ ∑ _j ∈ univ.erase i, exp Δ * exp (z i) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  rw [softmax_eq_div, div_le_div_iff₀ (by positivity) (by positivity), sum_const, nsmul_eq_mul,
    card_erase_eq]
  constructor <;> intro h <;> nlinarith [exp_pos Δ, exp_pos (z i)]

/-- **For $n \ge 1$ logits within $\Delta$ of each other, every softmax weight is at most
$e^\Delta / (e^\Delta + n - 1)$.** Let $\iota$ be a finite set of $n \ge 1$ indices and let $z$ be
logits with $z_j - z_k \le \Delta$ for all $j, k$. Then for every $i$,
$e^{z_i} / \sum_j e^{z_j} \le e^\Delta / (e^\Delta + n - 1)$.

Source: derived here, with its proof; related, in substance, to the dispersion of softmax weights in
P. Veličković, C. Perivolaropoulos, F. Barbero and R. Pascanu, *softmax is not enough (for sharp
out-of-distribution)*, preprint, 2024. -/
theorem softmax_le_of_forall_sub_le {z : ι → ℝ} {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ) (i : ι) :
    Real.softmax z i ≤ exp Δ / (exp Δ + (Fintype.card ι - 1)) := by
  classical
  rw [upper_iff]
  refine sum_le_sum fun j _ => ?_
  rw [← exp_add, exp_le_exp]
  linarith [hz i j]

/-- **For $n \ge 1$ logits within $\Delta$ of each other, every softmax weight is at least
$1 / (1 + (n - 1) e^\Delta)$.** Let $\iota$ be a finite set of $n \ge 1$ indices and let $z$ be
logits with $z_j - z_k \le \Delta$ for all $j, k$. Then for every $i$,
$e^{z_i} / \sum_j e^{z_j} \ge 1 / (1 + (n - 1) e^\Delta)$.

Source: derived here, with its proof. -/
theorem le_softmax_of_forall_sub_le {z : ι → ℝ} {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ) (i : ι) :
    1 / (1 + (Fintype.card ι - 1) * exp Δ) ≤ Real.softmax z i := by
  classical
  rw [lower_iff]
  refine sum_le_sum fun j _ => ?_
  rw [← exp_add, exp_le_exp]
  linarith [hz j i]

/-- **For $n \ge 1$ logits within $\Delta$ of each other, the weight of $z_i$ equals
$e^\Delta / (e^\Delta + n - 1)$ if and only if every other logit equals $z_i - \Delta$.** Let
$\iota$ be a finite set of $n \ge 1$ indices and let $z$ be logits with $z_j - z_k \le \Delta$ for
all $j, k$. Then for every $i$, $e^{z_i} / \sum_j e^{z_j} = e^\Delta / (e^\Delta + n - 1)$ if and
only if $z_j = z_i - \Delta$ for every $j \ne i$. For $n = 1$, or $\Delta = 0$, both sides hold
(tests).

Source: derived here, with its proof. -/
theorem softmax_eq_iff_of_forall_sub_le {z : ι → ℝ} {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ) (i : ι) :
    Real.softmax z i = exp Δ / (exp Δ + (Fintype.card ι - 1)) ↔ ∀ j ≠ i, z j = z i - Δ := by
  classical
  have hle : ∀ j ∈ univ.erase i, exp (z i) ≤ exp Δ * exp (z j) := fun j _ => by
    rw [← exp_add, exp_le_exp]
    linarith [hz i j]
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hS : 0 < ∑ j ∈ univ.erase i, exp (z j) + exp (z i) := by positivity
  have key : Real.softmax z i = exp Δ / (exp Δ + (Fintype.card ι - 1)) ↔
      ∑ j ∈ univ.erase i, exp (z i) = ∑ j ∈ univ.erase i, exp Δ * exp (z j) := by
    rw [softmax_eq_div, div_eq_div_iff (by positivity) (by positivity), sum_const, nsmul_eq_mul,
      card_erase_eq, ← mul_sum]
    constructor <;> intro h <;> nlinarith [exp_pos Δ, exp_pos (z i)]
  rw [key, sum_eq_sum_iff_of_le hle]
  constructor
  · intro h j hj
    have := h j (mem_erase.2 ⟨hj, mem_univ j⟩)
    rw [← exp_add, exp_eq_exp] at this
    linarith
  · intro h j hj
    rw [← exp_add, exp_eq_exp, h j (ne_of_mem_erase hj)]
    ring

/-- **For $n \ge 1$ logits within $\Delta$ of each other, the weight of $z_i$ equals
$1 / (1 + (n - 1) e^\Delta)$ if and only if every other logit equals $z_i + \Delta$.** Let $\iota$
be a finite set of $n \ge 1$ indices and let $z$ be logits with $z_j - z_k \le \Delta$ for all
$j, k$. Then for every $i$, $e^{z_i} / \sum_j e^{z_j} = 1 / (1 + (n - 1) e^\Delta)$ if and only if
$z_j = z_i + \Delta$ for every $j \ne i$. For $n = 1$, or $\Delta = 0$, both sides hold (tests).

Source: derived here, with its proof. -/
theorem softmax_eq_lower_iff_of_forall_sub_le {z : ι → ℝ} {Δ : ℝ} (hz : ∀ j k, z j - z k ≤ Δ)
    (i : ι) :
    Real.softmax z i = 1 / (1 + (Fintype.card ι - 1) * exp Δ) ↔ ∀ j ≠ i, z j = z i + Δ := by
  classical
  have hle : ∀ j ∈ univ.erase i, exp (z j) ≤ exp Δ * exp (z i) := fun j _ => by
    rw [← exp_add, exp_le_exp]
    linarith [hz j i]
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have key : Real.softmax z i = 1 / (1 + (Fintype.card ι - 1) * exp Δ) ↔
      ∑ j ∈ univ.erase i, exp (z j) = ∑ j ∈ univ.erase i, exp Δ * exp (z i) := by
    rw [softmax_eq_div, div_eq_div_iff (by positivity) (by positivity), sum_const, nsmul_eq_mul,
      card_erase_eq]
    constructor <;> intro h <;> nlinarith [exp_pos Δ, exp_pos (z i)]
  rw [key, sum_eq_sum_iff_of_le hle]
  constructor
  · intro h j hj
    have := h j (mem_erase.2 ⟨hj, mem_univ j⟩)
    rw [← exp_add, exp_eq_exp] at this
    linarith
  · intro h j hj
    rw [← exp_add, exp_eq_exp, h j (ne_of_mem_erase hj)]
    ring

end Cslib.MachineLearning.Attention
