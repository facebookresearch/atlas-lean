/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplexThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# For n ≥ 1 logits, sparsemax gives a logit weight 1 exactly when it leads all others by at least 1

Sparsemax maps $n \ge 1$ logits $z_1, \dots, z_n$ to weights $\max(w_i - \tau, 0)$, where
$w_i = z_i + (1 - \sum_j z_j)/n$ are the logits shifted to total mass one and $\tau \ge 0$ is the
threshold at which these weights sum to one. For $n \ge 2$ they can be $0$ and $1$, which softmax
weights cannot (tests).

* `sparsemax`: the weights, through the threshold `EuclideanSpace.simplexThreshold` of the shifted
  logits.
* `sparsemax_nonneg_and_sum`: for $n \ge 1$ logits, the weights are nonnegative and sum to one.
* `sparsemax_eq_one_iff`: for $n \ge 1$ logits, the weight of $z_k$ is $1$ exactly when every other
  logit is at most $z_k - 1$.
* `sparsemax_eq_zero_of_le`: for $n \ge 1$ logits, a logit at least $1$ below another one gets the
  weight $0$.
* `sparsemax_pos_iff`: for $n \ge 1$ logits, every weight is positive exactly when
  $\sum_i (z_i - \min_j z_j) < 1$.

**Reading.** For $n \ge 1$ logits with a gap of at least $1$ between the top logit and every other
one, sparsemax gives the top logit all the weight, whatever $n$. For the logits $(2, 0, 0)$ the
weights are $(1, 0, 0)$, while the softmax weight of the first logit is $e^2/(e^2 + 2)$; for the
logits $(1/2, 1/4, 0)$ they are $(7/12, 1/3, 1/12)$; and for every $z$ they are at least as close
to the shifted logits as every probability vector (tests).

## References

* A. F. T. Martins and R. F. Astudillo, *From softmax to sparsemax: a sparse model of attention and
  multi-label classification*, ICML 2016.
-/

@[expose] public section

namespace Cslib.MachineLearning.Attention

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Sparsemax.** For a finite set of $n$ logits $z$, let $w_i = z_i + (1 - \sum_j z_j)/n$ be, for
$n \ge 1$, the logits shifted to total mass one and $\tau$ the threshold of $w$ defined as the
largest value of $(\sum_{i \in S} w_i - 1)/|S|$ over the sets $S$ of logits, where the empty set
gives $0$ by the convention $a / 0 = 0$. The weight of $z_i$ is $\max(w_i - \tau, 0)$.

Source: introduced here as notation, for the sparsemax of A. F. T. Martins and R. F. Astudillo,
*From softmax to sparsemax: a sparse model of attention and multi-label classification*, ICML 2016,
for $n \ge 1$ the Euclidean projection of the logits onto the probability simplex, written here
through the threshold of the shifted logits.
-/
noncomputable def sparsemax (z : ι → ℝ) (l : ι) : ℝ :=
  max (z l + (1 - ∑ j, z j) / Fintype.card ι -
    EuclideanSpace.simplexThreshold fun j => z j + (1 - ∑ k, z k) / Fintype.card ι) 0

section Proofs

variable [Nonempty ι] (z : ι → ℝ)

-- the threshold of the shifted logits
private noncomputable def thr : ℝ :=
  EuclideanSpace.simplexThreshold fun j => z j + (1 - ∑ k, z k) / Fintype.card ι

-- the shifted logits sum to one
private lemma sum_shifted : ∑ j, (z j + (1 - ∑ k, z k) / Fintype.card ι) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

-- the weights written with the threshold of the shifted logits
omit [Nonempty ι] in
private lemma sparsemax_eq (i : ι) :
    sparsemax z i = max (z i + (1 - ∑ j, z j) / Fintype.card ι - thr z) 0 := rfl

-- the threshold is nonnegative and the weights sum to one
private lemma thr_spec : 0 ≤ thr z ∧ ∑ i, sparsemax z i = 1 :=
  EuclideanSpace.simplexThreshold_spec _ (sum_shifted z)

-- a weight is at most one
private lemma sparsemax_le_one (i : ι) : sparsemax z i ≤ 1 := by
  have h := (thr_spec z).2
  rw [← h]
  exact single_le_sum (f := fun j => sparsemax z j) (fun j _ => le_max_right _ _) (mem_univ i)

/-- **For $n \ge 1$ logits, the sparsemax weights are nonnegative and sum to one.** Let $\iota$ be a
nonempty finite set and $z$ logits on $\iota$. Then every weight is nonnegative, and the weights
sum to one.

Source: derived here, from the threshold formula of M. Casanellas, J. Fernández-Sánchez and M.
Garrote-López, *Distance to the stochastic part of phylogenetic varieties*, arXiv:1912.02138,
Section 3. -/
theorem sparsemax_nonneg_and_sum : (∀ l, 0 ≤ sparsemax z l) ∧ ∑ l, sparsemax z l = 1 :=
  ⟨fun _ => le_max_right _ _, (thr_spec z).2⟩

/-- **For $n \ge 1$ logits, the sparsemax weight of $z_k$ is $1$ exactly when every other logit is
at most $z_k - 1$.** Let $\iota$ be a nonempty finite set, $z$ logits on $\iota$ and $k \in \iota$.
Then the weight of $z_k$ is $1$ if and only if $z_j \le z_k - 1$ for every $j \ne k$.

Source: in substance, from the closed form of the threshold and the size of the support in A. F. T.
Martins and R. F. Astudillo, *From softmax to sparsemax: a sparse model of attention and multi-label
classification*, ICML 2016. Derived here: this statement. -/
theorem sparsemax_eq_one_iff (k : ι) : sparsemax z k = 1 ↔ ∀ j ≠ k, z j ≤ z k - 1 := by
  classical
  set c := (1 - ∑ j, z j) / Fintype.card ι
  set τ := thr z
  have hsum := (thr_spec z).2
  have hnn : ∀ i, 0 ≤ sparsemax z i := fun _ => le_max_right _ _
  constructor
  · intro hk j hj
    -- every other weight is zero
    have hrest : ∑ i ∈ univ.erase k, sparsemax z i = 0 := by
      rw [← add_sum_erase _ _ (mem_univ k), hk] at hsum
      linarith
    have hj0 : sparsemax z j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hrest j (mem_erase.2 ⟨hj, mem_univ j⟩)
    rw [sparsemax_eq] at hk hj0
    have h1 : z k + c - τ = 1 := by
      rcases le_total (z k + c - τ) 0 with h | h
      · rw [max_eq_right h] at hk; norm_num at hk
      · rwa [max_eq_left h] at hk
    have h2 : z j + c - τ ≤ 0 := by
      by_contra h
      push Not at h
      rw [max_eq_left h.le] at hj0
      linarith
    linarith
  · intro h
    refine le_antisymm (sparsemax_le_one z k) ?_
    by_contra hlt
    push Not at hlt
    -- every other weight is zero, so the total is less than one
    have hzero : ∀ j ∈ univ.erase k, sparsemax z j = 0 := fun j hj => by
      rw [sparsemax_eq]
      refine max_eq_right ?_
      have := h j (ne_of_mem_erase hj)
      rw [sparsemax_eq] at hlt
      have hk' : z k + c - τ < 1 := by
        rcases le_total (z k + c - τ) 0 with h' | h'
        · linarith
        · rwa [max_eq_left h'] at hlt
      linarith
    rw [← add_sum_erase _ _ (mem_univ k), sum_eq_zero hzero, add_zero] at hsum
    linarith

/-- **For $n \ge 1$ logits, a logit at least $1$ below another one gets the sparsemax weight $0$.**
Let $\iota$ be a nonempty finite set, $z$ logits on $\iota$ and $j, k \in \iota$ with
$z_j \le z_k - 1$. Then the weight of $z_j$ is $0$.

Source: in substance, from the closed form of the threshold and the size of the support in A. F. T.
Martins and R. F. Astudillo, *From softmax to sparsemax: a sparse model of attention and multi-label
classification*, ICML 2016. Derived here: this statement. -/
theorem sparsemax_eq_zero_of_le {j k : ι} (h : z j ≤ z k - 1) : sparsemax z j = 0 := by
  set c := (1 - ∑ j, z j) / Fintype.card ι
  set τ := thr z
  rw [sparsemax_eq]
  refine max_eq_right ?_
  by_contra hpos
  push Not at hpos
  have hk : 1 < sparsemax z k := by
    rw [sparsemax_eq]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  linarith [sparsemax_le_one z k]

/-- **For $n \ge 1$ logits, every sparsemax weight is positive exactly when
$\sum_i (z_i - \min_j z_j) < 1$.** Let $\iota$ be a nonempty finite set and $z$ logits on $\iota$.
Then every weight is positive if and only if the sum over $i$ of $z_i - \min_j z_j$ is less than
$1$.

Source: in substance, from the closed form of the threshold and the size of the support in A. F. T.
Martins and R. F. Astudillo, *From softmax to sparsemax: a sparse model of attention and multi-label
classification*, ICML 2016. Derived here: this statement. -/
theorem sparsemax_pos_iff :
    (∀ l, 0 < sparsemax z l) ↔ ∑ l, (z l - univ.inf' univ_nonempty z) < 1 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set c := (1 - ∑ j, z j) / n with hc
  set τ := thr z
  obtain ⟨hτ, hsum⟩ := thr_spec z
  set m := univ.inf' univ_nonempty z with hm
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty z
  have hmin : ∀ i, m ≤ z i := fun i => inf'_le _ (mem_univ i)
  have hshift : ∑ i, (z i + c) = 1 := sum_shifted z
  -- the condition says that every shifted logit is positive
  have hcond : ∑ i, (z i - m) < 1 ↔ 0 < m + c := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hn, hc]
    constructor <;> intro h
    · have : 0 < (1 - ∑ j, z j) / n + m := by
        rw [div_add' _ _ _ hn0.ne', lt_div_iff₀ hn0]
        linarith
      linarith
    · have : 0 < (1 - ∑ j, z j) / n + m := by linarith
      rw [div_add' _ _ _ hn0.ne', lt_div_iff₀ hn0] at this
      linarith
  rw [hcond]
  constructor
  · intro hpos
    -- every weight is `z i + c - τ`, so the total gives `τ = 0`
    have heq : ∀ i, sparsemax z i = z i + c - τ := fun i => by
      have := hpos i
      rw [sparsemax_eq] at this ⊢
      rcases le_total (z i + c - τ) 0 with h | h
      · rw [max_eq_right h] at this; exact absurd this (lt_irrefl 0)
      · exact max_eq_left h
    have hτ0 : τ = 0 := by
      have : ∑ i, sparsemax z i = ∑ i, (z i + c) - n * τ := by
        rw [sum_congr rfl fun i _ => heq i, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [hsum, hshift] at this
      nlinarith
    have := heq i₀
    rw [hτ0, sub_zero] at this
    rw [hm, hi₀]
    linarith [hpos i₀]
  · intro h i
    -- every shifted logit is positive, and the weights are at most the shifted logits
    have hw : ∀ j, 0 < z j + c := fun j => by linarith [hmin j]
    have hle : ∀ j ∈ univ, sparsemax z j ≤ z j + c := fun j _ => by
      rw [sparsemax_eq]
      exact max_le (by linarith) (hw j).le
    have heq : ∀ j ∈ univ, sparsemax z j = z j + c := by
      have := (sum_eq_sum_iff_of_le hle).1 (by rw [hsum, hshift])
      exact this
    rw [heq i (mem_univ i)]
    exact hw i

end Proofs

end Cslib.MachineLearning.Attention
