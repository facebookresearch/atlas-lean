/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeAdvantage
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# What dividing by the standard deviation of a group does

For each prompt a policy gives $K$ answers, each marked $1$ if right and $0$ if wrong. The advantage
of an answer is its mark minus the mean mark of the group, divided by the standard deviation of the
marks of the group, and a group with equal marks has all advantages $0$. What does the division
change? The policy is a softmax over finitely many answers, $p$ is its probability of a right
answer, and the update of the logits is the mean over the group of the advantage times the gradient
of the log-probability of the answer.

* `normalizedGain`: the polynomial
  $c_K(p) = \frac1K \sum_{k=1}^{K-1} \binom{K}{k} \sqrt{k(K-k)}\, p^{k-1} (1-p)^{K-k-1}$.
* `meanUpdate`: the mean over the groups of the update with advantages divided by the group's
  standard deviation.
* `meanUpdate_eq`: the mean update is $c_K(p)$ times the gradient of $p$ with respect to the logits,
  and $p(1-p)\, c_K(p)$ is the mean standard deviation of the marks of a group.
* `normalizedGain_bounds`: $2(K - 1)/K \le c_K(p) \le \sqrt{K - 1}$ on $[0, 1]$,
  $c_K(p) \le \sqrt{(K-1)/K}/\sqrt{p(1-p)}$, $c_2 = 1$, $c_3 = \sqrt2$, and
  $c_K(0) = c_K(1) = \sqrt{K - 1}$.
* `arcsin_objective`: with the policy's own standard deviation $\sqrt{p(1-p)}$, the mean update is
  the gradient of $2 \arcsin \sqrt p$, an objective that can prefer a lower mean probability of a
  right answer over several prompts.

**Reading.** On one prompt the division does not change the direction of the mean update, which is
that of the gradient of $p$; it changes its length. Without the division the mean update is
$((K - 1)/K)$ times the gradient of $p$, so for $K \ge 2$ the division multiplies it by a factor
between $2$ and $K/\sqrt{K - 1}$ (not formalized). Across prompts the factor $c_K(p)$ weighs the
prompts. For $K = 2$ and $K = 3$ it is constant; for $K \ge 4$ it is larger for a prompt that is
nearly always or nearly never solved than for a prompt with $p = 1/2$ (not formalized). Nothing is
claimed on whether this weighting is good or bad, on several prompts with shared parameters, on
clipped surrogates, on a constant added to the variance, on marks other than $0$ and $1$, or on
several steps.

## Implementation notes

The advantage of theorem `meanUpdate_eq` is `GroupRelativeAdvantage.groupAdvantage` with the
constant $0$; that of `arcsin_objective`, $(r_i - p)/\sqrt{p(1 - p)}$, is the value of
`GroupRelativeAdvantage.populationAdvantage` with the constant $0$ for a policy given as a
probability law. The mean over the groups is a sum over the tuples in `Fin K → Y`, reduced to a
binomial sum over the number of right answers by Pascal's rule; by symmetry each draw contributes
the same mean, after splitting the tuple at the draw with `Fin.insertNthEquiv`. The mean of
$\hat p(1 - \hat p)$, $\hat p$ the fraction of right answers in a group, comes from Bessel's
correction, `FiniteProbability.expectation_sampleVarUnbiased`, and the gradient of the softmax from
`Real.hasFDerivAt_dotProduct_softmax`.

## References

* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*,
  arXiv:2402.03300v3, Section 4.1.2 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.NormalizedGroups

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (sampleVar)
open Cslib.MachineLearning.GroupRelativeAdvantage (groupAdvantage)
open Real (softmax dotL arcsin)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Gain of the division by the group's standard deviation.** For a natural number $K$ and a real
number $p$,

$$c_K(p) = \frac{1}{K} \sum_{k=1}^{K-1} \binom{K}{k} \sqrt{k(K-k)}\, p^{k-1} (1-p)^{K-k-1},$$

a polynomial in $p$. For $K \le 1$ the sum is empty and $c_K = 0$.

Source: introduced here. -/
noncomputable def normalizedGain (K : ℕ) (p : ℝ) : ℝ :=
  1 / K * ∑ k ∈ Ioo 0 K,
    (K.choose k : ℝ) * √((k : ℝ) * (K - k)) * p ^ (k - 1) * (1 - p) ^ (K - k - 1)

/-- **Mean update with advantages divided by the group's standard deviation.** Let $Y$ be a finite
set of answers, $G \subseteq Y$ the right ones, $\pi$ real weights on $Y$ (the probabilities of the
answers) and $K$ a natural number. For a group $y_1, \dots, y_K$ of answers, mark $y_i$ with
$r_i = 1$ if it is right and $r_i = 0$ if not, let $\bar r$ be the mean mark and
$s^2 = \frac1K \sum_i (r_i - \bar r)^2$, and give $y_i$ the advantage $A_i = (r_i - \bar r)/s$, with
$0/0 = 0$, so that a group with equal marks has all advantages $0$. The update of the logits is

$$U(y) = \frac{1}{K} \sum_{i=1}^K A_i\, (e_{y_i} - \pi),$$

where $e_{y_i}$ is the indicator vector of $y_i$; for a softmax policy $e_{y_i} - \pi$ is the
gradient of $\log \pi(y_i)$ with respect to the logits. Its mean over $K$ independent draws from
$\pi$ is the sum over the groups $y \in Y^K$ of $\prod_i \pi(y_i)$ times $U(y)$.

Source: introduced here. Background: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models*, arXiv:2402.03300v3, Section 4.1.2 (not read; unverified). -/
noncomputable def meanUpdate (π : Y → ℝ) (G : Finset Y) (K : ℕ) (k : Y) : ℝ :=
  ∑ y : Fin K → Y, (∏ i, π (y i)) * (1 / K * ∑ i,
    groupAdvantage (fun j => if y j ∈ G then (1 : ℝ) else 0) 0 i *
      ((if y i = k then 1 else 0) - π k))

omit [Fintype Y] [DecidableEq Y] in
-- Pascal's rule for the binomial weights: conditioning on the first draw.
private theorem pascal_sum (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    p * ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * f (1 + s) +
      (1 - p) * ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * f (0 + s) =
    ∑ s ∈ range (n + 1 + 1), ((n + 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n + 1 - s) * f s := by
  set q := 1 - p
  -- the right side, after the first term and Pascal's rule
  have hR : ∑ s ∈ range (n + 1 + 1), ((n + 1).choose s : ℝ) * p ^ s * q ^ (n + 1 - s) * f s =
      p * ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * q ^ (n - s) * f (1 + s) +
        (∑ s ∈ range n, (n.choose (s + 1) : ℝ) * p ^ (s + 1) * q ^ (n - s) * f (s + 1) +
          q ^ (n + 1) * f 0) := by
    rw [sum_range_succ' (fun s => ((n + 1).choose s : ℝ) * p ^ s * q ^ (n + 1 - s) * f s)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    rw [sum_range_succ (fun s => (n.choose (s + 1) : ℝ) * p ^ (s + 1) * q ^ (n - s) * f (s + 1)),
      Nat.choose_succ_self, Nat.cast_zero, mul_sum]
    simp only [zero_mul, add_zero]
    have h1 : ∀ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ (s + 1) * q ^ (n - s) * f (s + 1) =
        p * ((n.choose s : ℝ) * p ^ s * q ^ (n - s) * f (1 + s)) := fun s _ => by
      rw [add_comm 1 s]; ring
    rw [sum_congr rfl h1]
    ring
  -- the second sum, after the term `s = 0`
  have hB : (1 - p) * ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * q ^ (n - s) * f (0 + s) =
      ∑ s ∈ range n, (n.choose (s + 1) : ℝ) * p ^ (s + 1) * q ^ (n - s) * f (s + 1) +
        q ^ (n + 1) * f 0 := by
    rw [mul_sum, sum_range_succ' (fun s => (1 - p) * ((n.choose s : ℝ) * p ^ s * q ^ (n - s) *
      f (0 + s)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, zero_add]
    have h2 : ∀ s ∈ range n, (1 - p) * ((n.choose (s + 1) : ℝ) * p ^ (s + 1) * q ^ (n - (s + 1)) *
        f (s + 1)) = (n.choose (s + 1) : ℝ) * p ^ (s + 1) * q ^ (n - s) * f (s + 1) := by
      intro s hs
      rw [show n - s = (n - (s + 1)) + 1 by have := mem_range.mp hs; omega]
      ring
    rw [sum_congr rfl h2]
    ring
  rw [hR, hB]

-- Sums over `n` independent draws of a function of the number of draws in `G` are binomial sums.
private theorem sum_prod_count {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y) :
    ∀ (n : ℕ) (f : ℕ → ℝ), ∑ y : Fin n → Y, (∏ i, π (y i)) * f (∑ i, if y i ∈ G then 1 else 0) =
      ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (∑ y ∈ G, π y) ^ s *
        (1 - ∑ y ∈ G, π y) ^ (n - s) * f s := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    set p := ∑ y ∈ G, π y
    set A1 := ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * f (1 + s)
    set A0 := ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * f (0 + s)
    rw [← (Fin.consEquiv (fun _ => Y)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.sum_univ_succ]
    have hL : ∀ a : Y, ∑ t : Fin n → Y, (π a * ∏ i, π (t i)) *
        f ((if a ∈ G then 1 else 0) + ∑ i, if t i ∈ G then 1 else 0) =
        π a * (if a ∈ G then A1 else A0) := by
      intro a
      have h : ∑ t : Fin n → Y, (∏ i, π (t i)) *
          f ((if a ∈ G then 1 else 0) + ∑ i, if t i ∈ G then 1 else 0) =
          if a ∈ G then A1 else A0 := by
        split_ifs
        · exact ih fun s => f (1 + s)
        · exact ih fun s => f (0 + s)
      rw [← h, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [sum_congr rfl fun a _ => hL a, ← pascal_sum]
    have e : ∀ a : Y, π a * (if a ∈ G then A1 else A0) =
        π a * A0 + (if a ∈ G then π a else 0) * (A1 - A0) := fun a => by split_ifs <;> ring
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, ← sum_mul, ← sum_mul, sum_ite_mem,
      univ_inter, hπ1]
    ring

omit [Fintype Y] [DecidableEq Y] in
-- For rewards in `{0, 1}` the sample variance is `m (1 - m)`, with `m` the sample mean.
private theorem sampleVar_of_sq_eq {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, r i * r i = r i) :
    sampleVar r = (∑ i, r i) / n * (1 - (∑ i, r i) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleVar]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sampleVar, MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin]
  have e : ∀ i, (r i - (∑ j, r j) / n) ^ 2 =
      r i - 2 * ((∑ j, r j) / n) * r i + ((∑ j, r j) / n) ^ 2 := fun i => by
    have := hr i
    ring_nf
    nlinarith [this]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit [DecidableEq Y] in
-- A sum over `n + 1` draws splits into the draw at `i` and the `n` others.
private theorem sum_insertNth (n : ℕ) (i : Fin (n + 1)) (F : (Fin (n + 1) → Y) → ℝ) :
    ∑ x : Fin (n + 1) → Y, F x = ∑ y, ∑ x : Fin n → Y, F (Fin.insertNth i y x) := by
  rw [← (Fin.insertNthEquiv (fun _ => Y) i).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype Y] [DecidableEq Y] in
-- The product of the probabilities of the draws, after inserting a draw at `i`.
private theorem prod_insertNth (π : Y → ℝ) {n : ℕ} (i : Fin (n + 1)) (y : Y) (x : Fin n → Y) :
    ∏ j, π ((Fin.insertNth i y x : Fin (n + 1) → Y) j) = π y * ∏ j, π (x j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype Y] [DecidableEq Y] in
-- Sums over the indices `1, …, n` of `Ioo 0 (n + 1)`, shifted to `range n`.
private theorem sum_Ioo_eq_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Ioo 0 (n + 1), g k = ∑ s ∈ range n, g (s + 1) := by
  rw [range_eq_Ico, sum_Ico_add' g 0 n 1]
  rfl

omit [Fintype Y] [DecidableEq Y] in
-- Square roots of products of fractions.
private theorem sqrt_div_mul_div {a b N : ℝ} (hN : 0 < N) :
    √(a / N * (b / N)) = √(a * b) / N := by
  rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hN.le]

-- The advantage of a draw with reward `b` in a group of `n + 1` draws whose `n` others have `s`
-- rewards `1`.
private noncomputable def adv (n : ℕ) (b s : ℝ) : ℝ :=
  (b - (b + s) / (n + 1)) / √((b + s) / (n + 1) * (1 - (b + s) / (n + 1)))

omit [Fintype Y] in
-- The group advantage of the draw at `i`, as a function of its reward and of the number of the
-- other draws in `G`.
private theorem groupAdvantage_insertNth (G : Finset Y) {n : ℕ} (i : Fin (n + 1)) (a : Y)
    (t : Fin n → Y) :
    groupAdvantage (fun j => if (Fin.insertNth i a t : Fin (n + 1) → Y) j ∈ G then (1 : ℝ) else 0)
      0 i = adv n (if a ∈ G then 1 else 0) ((∑ j, if t j ∈ G then 1 else 0 : ℕ) : ℝ) := by
  have hsum : ∑ j, (if (Fin.insertNth i a t : Fin (n + 1) → Y) j ∈ G then (1 : ℝ) else 0) =
      (if a ∈ G then 1 else 0) + ((∑ j, if t j ∈ G then 1 else 0 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hvar := sampleVar_of_sq_eq (n := n + 1)
    (r := fun j => if (Fin.insertNth i a t : Fin (n + 1) → Y) j ∈ G then (1 : ℝ) else 0)
    (fun j => by split_ifs <;> norm_num)
  rw [groupAdvantage, add_zero, hvar,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin, hsum,
    Fin.insertNth_apply_same, adv]
  push_cast
  rfl

-- The mean over `n + 1` draws of the advantage of the draw at `i`, when it is `k`.
private theorem sum_groupAdvantage_indicator {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y)
    (n : ℕ) (i : Fin (n + 1)) (k : Y) :
    ∑ y : Fin (n + 1) → Y, (∏ j, π (y j)) *
      (groupAdvantage (fun j => if y j ∈ G then (1 : ℝ) else 0) 0 i * (if y i = k then 1 else 0)) =
    π k * ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (∑ y ∈ G, π y) ^ s *
      (1 - ∑ y ∈ G, π y) ^ (n - s) * adv n (if k ∈ G then 1 else 0) s := by
  rw [sum_insertNth n i]
  have h : ∀ a : Y, ∑ t : Fin n → Y, (∏ j, π ((Fin.insertNth i a t : Fin (n + 1) → Y) j)) *
      (groupAdvantage (fun j => if (Fin.insertNth i a t : Fin (n + 1) → Y) j ∈ G then (1 : ℝ)
        else 0) 0 i * (if (Fin.insertNth i a t : Fin (n + 1) → Y) i = k then 1 else 0)) =
      if a = k then π k * ∑ t : Fin n → Y, (∏ j, π (t j)) *
        adv n (if k ∈ G then 1 else 0) ((∑ j, if t j ∈ G then 1 else 0 : ℕ) : ℝ) else 0 := by
    intro a
    simp only [prod_insertNth, groupAdvantage_insertNth, Fin.insertNth_apply_same]
    rcases eq_or_ne a k with rfl | hak
    · simp only [↓reduceIte, mul_one, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    · simp only [hak, ↓reduceIte, mul_zero, sum_const_zero]
  rw [sum_congr rfl fun a _ => h a, sum_ite_eq' univ k]
  simp only [mem_univ, ↓reduceIte]
  congr 1
  exact sum_prod_count hπ1 G n fun s => adv n (if k ∈ G then 1 else 0) s

omit [Fintype Y] [DecidableEq Y] in
-- The binomial mean of the advantage of a draw in `G`.
private theorem binomial_adv_one (p : ℝ) (n : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * adv n 1 s =
      normalizedGain (n + 1) p * (1 - p) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [sum_range_succ, normalizedGain, sum_Ioo_eq_sum_range]
  have hlast : adv n 1 n = 0 := by
    simp only [adv]
    rw [show (1 : ℝ) - (1 + n) / (n + 1) = 0 by field_simp; ring, zero_div]
  rw [hlast, mul_zero, add_zero, mul_sum, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  have hb : (0 : ℝ) < n - s := by
    have : (s : ℝ) < n := by exact_mod_cast hs'
    linarith
  have hadv : adv n 1 s = (n - s) / √((s + 1) * (n - s)) := by
    simp only [adv]
    rw [show (1 : ℝ) + s = s + 1 by ring, show (1 : ℝ) - (s + 1) / (n + 1) = (n - s) / (n + 1) by
      field_simp; ring, sqrt_div_mul_div hN]
    field_simp
  have hch : ((n : ℝ) + 1) * (n.choose s : ℝ) = ((n + 1).choose (s + 1) : ℝ) * (s + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n s
  have hsq : √((s + 1 : ℝ) * (n - s)) * √((s + 1 : ℝ) * (n - s)) = (s + 1) * (n - s) :=
    Real.mul_self_sqrt (by positivity)
  have hpos : 0 < √((s + 1 : ℝ) * (n - s)) := Real.sqrt_pos.mpr (by positivity)
  have hratio : ((n : ℝ) - s) / √((s + 1) * (n - s)) = √((s + 1) * (n - s)) / (s + 1) := by
    rw [div_eq_div_iff hpos.ne' (by positivity)]
    nlinarith [hsq]
  have hC : ((n + 1).choose (s + 1) : ℝ) = ((n : ℝ) + 1) * (n.choose s) / (s + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith [hch]
  have hq : (1 - p) ^ (n - s) = (1 - p) ^ (n - s - 1) * (1 - p) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hadv, hratio, hq, show n + 1 - (s + 1) - 1 = n - s - 1 by omega, show s + 1 - 1 = s by omega]
  push_cast
  rw [show ((n : ℝ) + 1 - (s + 1)) = n - s by ring, hC]
  field_simp

omit [Fintype Y] [DecidableEq Y] in
-- The binomial mean of the advantage of a draw outside `G`.
private theorem binomial_adv_zero (p : ℝ) (n : ℕ) :
    ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * adv n 0 s =
      normalizedGain (n + 1) p * (0 - p) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [sum_range_succ', normalizedGain, sum_Ioo_eq_sum_range]
  have hfirst : adv n 0 ((0 : ℕ) : ℝ) = 0 := by simp [adv]
  rw [hfirst, mul_zero, add_zero, mul_sum, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  have hb : (0 : ℝ) < n - s := by
    have : (s : ℝ) < n := by exact_mod_cast hs'
    linarith
  have hadv : adv n 0 ((s + 1 : ℕ) : ℝ) = -(s + 1) / √((s + 1) * (n - s)) := by
    simp only [adv]
    push_cast
    rw [show (0 : ℝ) + (s + 1) = s + 1 by ring, show (1 : ℝ) - (s + 1) / (n + 1) = (n - s) / (n + 1)
      by field_simp; ring, sqrt_div_mul_div hN]
    field_simp
    ring
  have hch : (n.choose (s + 1) : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose (s + 1) : ℝ) * (n - s) := by
    have h := Nat.choose_mul_succ_eq n (s + 1)
    rw [show n + 1 - (s + 1) = n - s by omega] at h
    have h2 : ((n - s : ℕ) : ℝ) = n - s := by rw [Nat.cast_sub hs'.le]
    rw [← h2]
    exact_mod_cast h
  have hsq : √((s + 1 : ℝ) * (n - s)) * √((s + 1 : ℝ) * (n - s)) = (s + 1) * (n - s) :=
    Real.mul_self_sqrt (by positivity)
  have hpos : 0 < √((s + 1 : ℝ) * (n - s)) := Real.sqrt_pos.mpr (by positivity)
  have hratio : -((s : ℝ) + 1) / √((s + 1) * (n - s)) = -(√((s + 1) * (n - s)) / (n - s)) := by
    rw [neg_div, neg_inj, div_eq_div_iff hpos.ne' hb.ne']
    nlinarith [hsq]
  have hC : ((n + 1).choose (s + 1) : ℝ) = (n.choose (s + 1)) * ((n : ℝ) + 1) / (n - s) := by
    rw [eq_div_iff hb.ne']
    linarith [hch]
  rw [hadv, hratio, show n - (s + 1) = n - s - 1 by omega, show n + 1 - (s + 1) - 1 = n - s - 1 by
    omega, show s + 1 - 1 = s by omega, pow_succ]
  push_cast
  rw [show ((n : ℝ) + 1 - (s + 1)) = n - s by ring, hC]
  field_simp
  ring

omit [Fintype Y] [DecidableEq Y] in
-- The binomial mean of `√(m (1 - m))`, `m` the fraction of the `K` draws in `G`.
private theorem binomial_sqrt_var (p : ℝ) (K : ℕ) :
    ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
      √((s : ℝ) / K * (1 - s / K)) = p * (1 - p) * normalizedGain K p := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [normalizedGain]
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hN : (0 : ℝ) < n + 1 := by positivity
  rw [sum_range_succ', sum_range_succ, normalizedGain, sum_Ioo_eq_sum_range]
  have hlast : √(((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (1 - ((n + 1 : ℕ) : ℝ) /
      ((n + 1 : ℕ) : ℝ))) = 0 := by
    rw [div_self (by positivity), sub_self, mul_zero, Real.sqrt_zero]
  rw [hlast]
  simp only [Nat.cast_zero, zero_div, zero_mul, Real.sqrt_zero, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  have hb : (0 : ℝ) < n - s := by
    have : (s : ℝ) < n := by exact_mod_cast hs'
    linarith
  have hsq : √(((s + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (1 - ((s + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      = √((s + 1) * (n - s)) / (n + 1) := by
    push_cast
    rw [show (1 : ℝ) - (s + 1) / (n + 1) = (n - s) / (n + 1) by field_simp; ring,
      sqrt_div_mul_div hN]
  rw [hsq, show n + 1 - (s + 1) = n - s by omega, show s + 1 - 1 = s by omega]
  have hq : (1 - p) ^ (n - s) = (1 - p) ^ (n - s - 1) * (1 - p) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hq]
  push_cast
  rw [show ((n : ℝ) + 1 - (s + 1)) = n - s by ring]
  field_simp
  ring

/-- **For $K$ independent answers from a softmax policy $\pi$, marked $1$ if right and $0$ if wrong,
the mean of the update with advantages divided by the group's standard deviation is the gradient of
the probability $p$ of a right answer with respect to the logits, times a factor $c_K(p)$ that
depends only on $K$ and $p$.** Let $Y$ be a finite set of answers, $G \subseteq Y$ the right ones,
$\pi$ real weights on $Y$ with $\sum_y \pi(y) = 1$, $p = \sum_{y \in G} \pi(y)$, $K$ a natural
number, $\bar U$ the mean update with advantages divided by the group's standard deviation, $c_K$
the gain of the division, and, for a group of $K$ draws, $\hat p$ the fraction of right answers.
Then:

1. $\bar U(k) = c_K(p)\, \pi(k) (1[k \in G] - p)$ for every answer $k$;
2. $p(1 - p)\, c_K(p)$ is the mean over the groups of $\sqrt{\hat p (1 - \hat p)}$, the standard
   deviation of the marks of the group;
3. if $\pi$ is the softmax of logits $z$, then $(\pi(k)(1[k \in G] - p))_{k \in Y}$ is the gradient
   of $p$ with respect to $z$.

A group with equal marks gives no update, and for $K \le 1$ the mean update is $0$.

Source: derived here. Background: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models*, arXiv:2402.03300v3, Section 4.1.2 (not read; unverified). -/
theorem meanUpdate_eq {π : Y → ℝ} (hπ1 : ∑ y, π y = 1) (G : Finset Y)
    (K : ℕ) :
    meanUpdate π G K = (fun k => normalizedGain K (∑ y ∈ G, π y) *
      (π k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, π y))) ∧
    (∑ y ∈ G, π y) * (1 - ∑ y ∈ G, π y) * normalizedGain K (∑ y ∈ G, π y) =
      ∑ y : Fin K → Y, (∏ i, π (y i)) * √(sampleVar fun i => if y i ∈ G then (1 : ℝ) else 0) ∧
    ∀ z : Y → ℝ, softmax z = π → HasFDerivAt (fun w => ∑ y ∈ G, softmax w y)
      (dotL fun k => π k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, π y)) z := by
  refine ⟨funext fun k => ?_, ?_, fun z hz => ?_⟩
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [meanUpdate, normalizedGain]
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    -- the term `- π k` of the score drops out, since the advantages sum to `0`
    have hrow : ∀ y : Fin (n + 1) → Y,
        ∑ i, groupAdvantage (fun j => if y j ∈ G then (1 : ℝ) else 0) 0 i *
          ((if y i = k then 1 else 0) - π k) =
        ∑ i, groupAdvantage (fun j => if y j ∈ G then (1 : ℝ) else 0) 0 i *
          (if y i = k then 1 else 0) := by
      intro y
      simp only [mul_sub, sum_sub_distrib, ← sum_mul,
        Cslib.MachineLearning.GroupRelativeAdvantage.sum_groupAdvantage, zero_mul, sub_zero]
    have hswap : meanUpdate π G (n + 1) k = 1 / ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1),
        ∑ y : Fin (n + 1) → Y, (∏ j, π (y j)) *
          (groupAdvantage (fun j => if y j ∈ G then (1 : ℝ) else 0) 0 i *
            (if y i = k then 1 else 0)) := by
      simp only [meanUpdate, hrow, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
    rw [hswap, sum_congr rfl fun i _ => sum_groupAdvantage_indicator hπ1 G n i k, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel hn, one_mul]
    by_cases hk : k ∈ G
    · simp only [hk, ↓reduceIte]
      rw [binomial_adv_one]
      ring
    · simp only [hk, ↓reduceIte]
      rw [binomial_adv_zero]
      ring
  · have hc : ∀ y : Fin K → Y, ∑ i, (if y i ∈ G then (1 : ℝ) else 0) =
        ((∑ i, if y i ∈ G then 1 else 0 : ℕ) : ℝ) := fun y => by push_cast; rfl
    have hv : ∀ y : Fin K → Y, sampleVar (fun i => if y i ∈ G then (1 : ℝ) else 0) =
        ((∑ i, if y i ∈ G then 1 else 0 : ℕ) : ℝ) / K *
          (1 - ((∑ i, if y i ∈ G then 1 else 0 : ℕ) : ℝ) / K) := fun y => by
      rw [sampleVar_of_sq_eq (fun i => by split_ifs <;> norm_num), hc]
    simp only [hv]
    rw [sum_prod_count hπ1 G K fun s => √((s : ℝ) / K * (1 - s / K)), binomial_sqrt_var]
  · have : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hπ1
    have h := Real.hasFDerivAt_dotProduct_softmax (fun y => if y ∈ G then (1 : ℝ) else 0) z
    have hdot : ∀ w : Y → ℝ, (fun y => if y ∈ G then (1 : ℝ) else 0) ⬝ᵥ softmax w =
        ∑ y ∈ G, softmax w y := fun w => by
      simp only [dotProduct, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    simp only [hdot] at h
    simp only [hz] at h
    exact h

omit [Fintype Y] [DecidableEq Y] in
-- The binomial mean of `m (1 - m)`, `m` the fraction of successes among `K ≥ 2` draws: Bessel's
-- correction.
private theorem binomial_var (p : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
      ((s : ℝ) / K * (1 - s / K)) = p * (1 - p) * ((K - 1) / K) := by
  set π : Fin 2 → ℝ := ![1 - p, p]
  have hπ1 : ∑ a, π a = 1 := by simp [π, Fin.sum_univ_two]
  have hp : ∑ a ∈ ({1} : Finset (Fin 2)), π a = p := by simp [π]
  have h := sum_prod_count hπ1 {1} K fun s => (s : ℝ) / K * (1 - s / K)
  rw [hp] at h
  rw [← h]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hv : ∀ y : Fin K → Fin 2, ((∑ i, if y i ∈ ({1} : Finset (Fin 2)) then 1 else 0 : ℕ) : ℝ) /
      K * (1 - ((∑ i, if y i ∈ ({1} : Finset (Fin 2)) then 1 else 0 : ℕ) : ℝ) / K) =
      (K - 1) / K * MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
        (fun i => if y i ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0) := by
    intro y
    rw [MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_mul_sampleVar,
      sampleVar_of_sq_eq (fun i => by split_ifs <;> norm_num), Fintype.card_fin]
    have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
  simp only [hv]
  have hB := MathlibExt.Probability.FiniteProbability.expectation_sampleVarUnbiased hπ1
    (ι := Fin K) (by simpa using hK) (fun a => if a ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0)
  simp only [MathlibExt.Probability.FiniteProbability.expectation] at hB
  have e : ∀ y : Fin K → Fin 2, (∏ i, π (y i)) * ((K - 1) / K *
      MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
        (fun i => if y i ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0)) =
      (K - 1) / K * ((∏ i, π (y i)) * MathlibExt.Probability.FiniteProbability.sampleVarUnbiased
        (fun i => if y i ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0)) := fun y => by ring
  rw [sum_congr rfl fun y _ => e y, ← mul_sum, hB]
  simp [MathlibExt.Probability.FiniteProbability.variance,
    MathlibExt.Probability.FiniteProbability.expectation, π, Fin.sum_univ_two]
  ring

omit [Fintype Y] [DecidableEq Y] in
-- The binomial weights sum to `1`.
private theorem binomial_sum_one (p : ℝ) (K : ℕ) :
    ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) = 1 := by
  calc ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) =
      ∑ s ∈ range (K + 1), p ^ s * (1 - p) ^ (K - s) * (K.choose s : ℝ) :=
        sum_congr rfl fun s _ => by ring
    _ = (p + (1 - p)) ^ K := (add_pow _ _ _).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

omit [Fintype Y] [DecidableEq Y] in
-- The value of `c_K` at `0`.
private theorem normalizedGain_zero (K : ℕ) : normalizedGain K 0 = √(K - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [normalizedGain, Real.sqrt_eq_zero_of_nonpos]
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [normalizedGain, sum_Ioo_eq_sum_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sum_eq_single 0 (fun s _ hs => by simp [zero_pow hs]) (fun h => absurd (mem_range.mpr hn) h)]
  push_cast
  simp only [Nat.choose_one_right, pow_zero, mul_one, one_mul, sub_zero, one_pow]
  push_cast
  rw [show ((n : ℝ) + 1 - 1) = n by ring]
  field_simp

omit [Fintype Y] [DecidableEq Y] in
-- The value of `c_K` at `1`.
private theorem normalizedGain_one (K : ℕ) : normalizedGain K 1 = √(K - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [normalizedGain, Real.sqrt_eq_zero_of_nonpos]
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [normalizedGain, sum_Ioo_eq_sum_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sum_eq_single (n - 1) (fun s hs hs' => by
      have : n - s - 1 ≠ 0 := by have := mem_range.mp hs; omega
      simp [this]) (fun h => absurd (mem_range.mpr (by omega)) h)]
  rw [show n - 1 + 1 = n by omega, show n + 1 - n - 1 = 0 by omega, Nat.choose_succ_self_right]
  push_cast
  simp only [one_pow, pow_zero, mul_one]
  rw [show ((n : ℝ) + 1 - n) = 1 by ring, show ((n : ℝ) + 1 - 1) = n by ring, mul_one]
  field_simp

omit [Fintype Y] [DecidableEq Y] in
-- `√(K - 1) ≥ 2 (K - 1) / K`, since `(K - 2)² ≥ 0`.
private theorem sqrt_ge_two_mul (K : ℕ) : 2 * ((K : ℝ) - 1) / K ≤ √((K : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr := Real.sqrt_nonneg ((K : ℝ) - 1)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ K - 1 by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (√((K : ℝ) - 1) - 1), sq_nonneg ((K : ℝ) - 2)]

/-- **For every $K$ and $p \in [0, 1]$, $2(K - 1)/K \le c_K(p) \le \sqrt{K - 1}$; for $0 < p < 1$,
also $c_K(p) \le \sqrt{(K - 1)/K}/\sqrt{p(1 - p)}$; $c_2 = 1$ and $c_3 = \sqrt2$, and $c_K$ is
continuous with $c_K(0) = c_K(1) = \sqrt{K - 1}$.** Let $c_K$ be the gain of the division by the
group's standard deviation. Then:

1. $2(K - 1)/K \le c_K(p) \le \sqrt{K - 1}$ for every natural number $K$ and every $p \in [0, 1]$;
2. $c_K(p) \le \sqrt{(K - 1)/K}/\sqrt{p(1 - p)}$ for every $K$ and $0 < p < 1$;
3. $c_2(p) = 1$ and $c_3(p) = \sqrt2$ for every real $p$;
4. for every $K$, $c_K$ is continuous and $c_K(0) = c_K(1) = \sqrt{K - 1}$.

The values at $p = 0$ and $p = 1$ are values of the polynomial, not of an update: when every answer
is right or every answer is wrong, every group has equal marks and there is no update. For $K = 0$
the bounds hold with $u/0 = 0$ and the square root of a negative number equal to $0$.

Source: derived here. Background: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models*, arXiv:2402.03300v3, Section 4.1.2 (not read; unverified). -/
theorem normalizedGain_bounds :
    (∀ (K : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
      2 * (K - 1) / K ≤ normalizedGain K p ∧ normalizedGain K p ≤ √(K - 1)) ∧
    (∀ (K : ℕ) (p : ℝ), 0 < p → p < 1 →
      normalizedGain K p ≤ √((K - 1) / K) / √(p * (1 - p))) ∧
    (∀ p, normalizedGain 2 p = 1) ∧ (∀ p, normalizedGain 3 p = √2) ∧
    ∀ K : ℕ, Continuous (normalizedGain K) ∧ normalizedGain K 0 = √(K - 1) ∧
      normalizedGain K 1 = √(K - 1) := by
  -- for `K ≤ 1` the gain is `0`
  have hsmall : ∀ K : ℕ, K ≤ 1 → ∀ p, normalizedGain K p = 0 := by
    intro K hK p
    have : Ioo 0 K = ∅ := by ext k; simp only [mem_Ioo, Finset.notMem_empty, iff_false]; omega
    simp [normalizedGain, this]
  -- the gain as a binomial mean, and the two moments it is compared with
  have hmean : ∀ (K : ℕ) (p : ℝ), p * (1 - p) * normalizedGain K p =
      ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
        √((s : ℝ) / K * (1 - s / K)) := fun K p => (binomial_sqrt_var p K).symm
  have hw : ∀ (K : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ s ∈ range (K + 1),
      0 ≤ (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) := fun K p h0 h1 s _ => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hx : ∀ (K : ℕ), ∀ s ∈ range (K + 1), 0 ≤ (s : ℝ) / K * (1 - s / K) ∧
      (s : ℝ) / K * (1 - s / K) ≤ 1 / 4 := by
    intro K s hs
    have hsK : (s : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hs)
    have h1 : (s : ℝ) / K ≤ 1 := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · simp [hK]
      · exact div_le_one_of_le₀ hsK (by positivity)
    have h0 : 0 ≤ (s : ℝ) / K := by positivity
    exact ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg ((s : ℝ) / K - 1 / 2)]⟩
  have hlow : ∀ K : ℕ, 2 ≤ K → ∀ p : ℝ, 0 < p → p < 1 → 2 * (K - 1) / K ≤ normalizedGain K p := by
    intro K hK p hp0 hp1
    have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    refine le_of_mul_le_mul_left ?_ hpq
    rw [hmean]
    calc p * (1 - p) * (2 * (K - 1) / K) = ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s *
          (1 - p) ^ (K - s) * (2 * ((s : ℝ) / K * (1 - s / K))) := by
          simp only [← mul_assoc _ (2 : ℝ), mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ), ← mul_sum,
            binomial_var p hK]
          ring
      _ ≤ _ := sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (by
          obtain ⟨h0, h4⟩ := hx K s hs
          have hsq := Real.sq_sqrt h0
          have hs0 := Real.sqrt_nonneg ((s : ℝ) / K * (1 - s / K))
          have hle : √((s : ℝ) / K * (1 - s / K)) ≤ 1 / 2 := by
            rw [show (1 : ℝ) / 2 = √(1 / 4) by
              rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt h4
          nlinarith) (hw K p hp0.le hp1.le s hs)
  have hup1 : ∀ K : ℕ, 2 ≤ K → ∀ p : ℝ, 0 < p → p < 1 → normalizedGain K p ≤ √(K - 1) := by
    intro K hK p hp0 hp1
    have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK1 : (0 : ℝ) < K - 1 := by linarith
    have hr : 0 < √((K : ℝ) - 1) := Real.sqrt_pos.mpr hK1
    refine le_of_mul_le_mul_left ?_ hpq
    rw [hmean]
    calc _ ≤ ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
          (K / √((K : ℝ) - 1) * ((s : ℝ) / K * (1 - s / K))) :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (by
            obtain ⟨h0, -⟩ := hx K s hs
            have hsK := Nat.lt_succ_iff.mp (mem_range.mp hs)
            rcases Nat.eq_zero_or_pos s with rfl | hs0
            · simp
            rcases eq_or_lt_of_le hsK with rfl | hlt
            · simp [div_self (by positivity : (s : ℝ) ≠ 0)]
            -- `m (1 - m) ≥ (K - 1) / K²` when `0 < s < K`
            have hm : ((K : ℝ) - 1) / K ^ 2 ≤ (s : ℝ) / K * (1 - s / K) := by
              have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
              have h2 : (s : ℝ) + 1 ≤ K := by exact_mod_cast hlt
              rw [div_le_iff₀ (by positivity)]
              field_simp
              nlinarith
            have hsq : √(((K : ℝ) - 1) / K ^ 2) = √((K : ℝ) - 1) / K := by
              rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
            have hroot := Real.sqrt_le_sqrt hm
            rw [hsq] at hroot
            set x := (s : ℝ) / K * (1 - s / K) with hxdef
            have hx2 := Real.mul_self_sqrt h0
            have hKpos : (0 : ℝ) < K := by linarith
            have hrK : √((K : ℝ) - 1) ≤ K * √x := by
              rw [div_le_iff₀ hKpos] at hroot
              linarith
            have key : √x * √((K : ℝ) - 1) ≤ K * x := by
              nlinarith [Real.sqrt_nonneg x]
            calc √x = √x * √((K : ℝ) - 1) / √((K : ℝ) - 1) := by field_simp
              _ ≤ K * x / √((K : ℝ) - 1) := div_le_div_of_nonneg_right key hr.le
              _ = K / √((K : ℝ) - 1) * x := by ring) (hw K p hp0.le hp1.le s hs)
      _ = p * (1 - p) * √((K : ℝ) - 1) := by
          simp only [← mul_assoc _ ((K : ℝ) / √((K : ℝ) - 1)),
            mul_comm _ ((K : ℝ) / √((K : ℝ) - 1)),
            mul_assoc ((K : ℝ) / √((K : ℝ) - 1)), ← mul_sum, binomial_var p hK]
          have hsq := Real.mul_self_sqrt hK1.le
          field_simp
          nlinarith [hsq]
  have hup2 : ∀ (K : ℕ) (p : ℝ), 0 < p → p < 1 →
      normalizedGain K p ≤ √((K - 1) / K) / √(p * (1 - p)) := by
    intro K p hp0 hp1
    rcases le_or_gt K 1 with hK | hK
    · rw [hsmall K hK p]
      positivity
    have hK2 : 2 ≤ K := hK
    have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    set M := p * (1 - p) * (((K : ℝ) - 1) / K) with hM
    have hM0 : 0 < M := mul_pos hpq (div_pos (by linarith) (by linarith))
    have hrM : 0 < √M := Real.sqrt_pos.mpr hM0
    -- `√x ≤ (x + M) / (2 √M)`
    have hamgm : ∀ x : ℝ, 0 ≤ x → √x ≤ (x + M) / (2 * √M) := by
      intro x hx
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√x - √M), Real.sq_sqrt hx, Real.sq_sqrt hM0.le]
    have hbound : p * (1 - p) * normalizedGain K p ≤ √M := by
      rw [hmean]
      calc _ ≤ ∑ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
            (((s : ℝ) / K * (1 - s / K) + M) / (2 * √M)) :=
            sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hamgm _ (hx K s hs).1)
              (hw K p hp0.le hp1.le s hs)
        _ = √M := by
            have e : ∀ s ∈ range (K + 1), (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) *
                (((s : ℝ) / K * (1 - s / K) + M) / (2 * √M)) =
                ((K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) * ((s : ℝ) / K * (1 - s / K)) +
                  M * ((K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s))) / (2 * √M) :=
              fun s _ => by ring
            rw [sum_congr rfl e, ← sum_div, sum_add_distrib, ← mul_sum, binomial_var p hK2,
              binomial_sum_one, ← hM]
            have := Real.mul_self_sqrt hM0.le
            field_simp
            nlinarith [this]
    have hsplit : √M = √(((K : ℝ) - 1) / K) * √(p * (1 - p)) := by
      rw [hM, mul_comm, Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hpq)]
    have hs := Real.mul_self_sqrt hpq.le
    have hs0 := Real.sqrt_pos.mpr hpq
    rw [hsplit] at hbound
    have h2 : √(p * (1 - p)) * (√(p * (1 - p)) * normalizedGain K p) ≤
        √(p * (1 - p)) * √(((K : ℝ) - 1) / K) := by
      calc √(p * (1 - p)) * (√(p * (1 - p)) * normalizedGain K p) =
          (√(p * (1 - p)) * √(p * (1 - p))) * normalizedGain K p := by ring
        _ = p * (1 - p) * normalizedGain K p := by rw [hs]
        _ ≤ √(((K : ℝ) - 1) / K) * √(p * (1 - p)) := hbound
        _ = √(p * (1 - p)) * √(((K : ℝ) - 1) / K) := by ring
    have := le_of_mul_le_mul_left h2 hs0
    linarith
  refine ⟨fun K p hp0 hp1 => ?_, hup2, fun p => ?_, fun p => ?_,
    fun K => ⟨?_, normalizedGain_zero K,
    normalizedGain_one K⟩⟩
  · rcases le_or_gt K 1 with hK | hK
    · rw [hsmall K hK p]
      refine ⟨?_, Real.sqrt_nonneg _⟩
      interval_cases K <;> simp
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · rw [normalizedGain_zero]
      exact ⟨sqrt_ge_two_mul K, le_rfl⟩
    rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [normalizedGain_one]
      exact ⟨sqrt_ge_two_mul K, le_rfl⟩
    exact ⟨hlow K hK p hp0' hp1', hup1 K hK p hp0' hp1'⟩
  · rw [normalizedGain, show (Ioo 0 2 : Finset ℕ) = Ioo 0 (1 + 1) from rfl, sum_Ioo_eq_sum_range]
    norm_num
  · rw [normalizedGain, show (Ioo 0 3 : Finset ℕ) = Ioo 0 (2 + 1) from rfl, sum_Ioo_eq_sum_range]
    simp [sum_range_succ]
    norm_num
    ring
  · unfold normalizedGain
    fun_prop

/-- **With the policy's own standard deviation and $0 < p < 1$, the mean update of a group is the
gradient of $2 \arcsin \sqrt p$; the objective $2 \arcsin \sqrt p$ prefers the probabilities
$(1/2, 19/20)$ of a right answer on two prompts to $(3/4, 3/4)$, although their mean is lower.** Let
$Y$ be a finite set of answers, $G \subseteq Y$ the right ones, $\pi$ real weights on $Y$ with
$\sum_y \pi(y) = 1$, $p = \sum_{y \in G} \pi(y)$ and $\sigma = \sqrt{p(1 - p)}$, with $u/0 = 0$.
Then:

1. if $\pi$ is the softmax of logits $z$ and $0 < p < 1$, the gradient of $2 \arcsin \sqrt p$ with
   respect to $z$ is $(\pi(k)(1[k \in G] - p)/\sigma)_{k \in Y}$;
2. for every $K \ge 1$ and every answer $k$, the mean over $K$ independent draws from $\pi$ of
   $\frac1K \sum_i ((r_i - p)/\sigma)(1[y_i = k] - \pi(k))$, where $r_i$ is the mark of $y_i$, is
   $\pi(k)(1[k \in G] - p)/\sigma$;
3. $2 \arcsin \sqrt{3/4} + 2 \arcsin \sqrt{3/4} < 2 \arcsin \sqrt{1/2} + 2 \arcsin \sqrt{19/20}$,
   while $(1/2 + 19/20)/2 = 29/40 < 3/4$.

Source: derived here. Background: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models*, arXiv:2402.03300v3, Section 4.1.2 (not read; unverified). -/
theorem arcsin_objective (G : Finset Y) :
    (∀ z : Y → ℝ, 0 < ∑ y ∈ G, softmax z y → ∑ y ∈ G, softmax z y < 1 →
      HasFDerivAt (fun w => 2 * arcsin √(∑ y ∈ G, softmax w y))
        (dotL fun k => softmax z k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, softmax z y) /
          √((∑ y ∈ G, softmax z y) * (1 - ∑ y ∈ G, softmax z y))) z) ∧
    (∀ (π : Y → ℝ), ∑ y, π y = 1 → ∀ K : ℕ, 1 ≤ K → ∀ k,
      ∑ y : Fin K → Y, (∏ i, π (y i)) * (1 / K * ∑ i,
        ((if y i ∈ G then 1 else 0) - ∑ y ∈ G, π y) /
          √((∑ y ∈ G, π y) * (1 - ∑ y ∈ G, π y)) * ((if y i = k then 1 else 0) - π k)) =
        π k * ((if k ∈ G then 1 else 0) - ∑ y ∈ G, π y) /
          √((∑ y ∈ G, π y) * (1 - ∑ y ∈ G, π y))) ∧
    2 * arcsin √(3 / 4) + 2 * arcsin √(3 / 4) < 2 * arcsin √(1 / 2) + 2 * arcsin √(19 / 20) ∧
    (1 / 2 + 19 / 20) / 2 < (3 / 4 + 3 / 4 : ℝ) / 2 := by
  refine ⟨fun z hp0 hp1 => ?_, fun π hπ1 K hK k => ?_, ?_, by norm_num⟩
  · -- the chain rule, with the derivative of the softmax mean
    obtain ⟨y₀, -⟩ : G.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hp0
    have : Nonempty Y := ⟨y₀⟩
    set p := ∑ y ∈ G, softmax z y with hp
    have hf := Real.hasFDerivAt_dotProduct_softmax (fun y => if y ∈ G then (1 : ℝ) else 0) z
    have hdot : ∀ w : Y → ℝ, (fun y => if y ∈ G then (1 : ℝ) else 0) ⬝ᵥ softmax w =
        ∑ y ∈ G, softmax w y := fun w => by
      simp only [dotProduct, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    simp only [hdot] at hf
    have hsq : HasDerivAt (fun q : ℝ => √q) (1 / (2 * √p)) p := Real.hasDerivAt_sqrt hp0.ne'
    have hsp : √p ^ 2 = p := Real.sq_sqrt hp0.le
    have hs1 : √p < 1 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt hp0.le hp1
    have has := Real.hasDerivAt_arcsin (x := √p) (by linarith [Real.sqrt_nonneg p]) hs1.ne
    have hg : HasDerivAt (fun q : ℝ => 2 * arcsin √q) (1 / √(p * (1 - p))) p := by
      have h := (has.comp p hsq).const_mul 2
      refine h.congr_deriv ?_
      rw [hsp, Real.sqrt_mul hp0.le]
      have h1 : 0 < √p := Real.sqrt_pos.mpr hp0
      have h2 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
      field_simp
    have hc := hg.comp_hasFDerivAt z hf
    have hlin : (dotL fun k => softmax z k * ((if k ∈ G then 1 else 0) - p) / √(p * (1 - p))) =
        (1 / √(p * (1 - p))) • dotL fun i => softmax z i *
          ((if i ∈ G then 1 else 0) - ∑ y ∈ G, softmax z y) := by
      refine ContinuousLinearMap.ext fun (w : Y → ℝ) => ?_
      change _ = (1 / √(p * (1 - p))) * (dotL fun i => softmax z i *
        ((if i ∈ G then 1 else 0) - ∑ y ∈ G, softmax z y)) w
      rw [Real.dotL_apply, Real.dotL_apply, ← hp]
      simp only [dotProduct, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hlin]
    exact hc
  · -- each draw contributes the same mean
    set p := ∑ y ∈ G, π y
    set σ := √(p * (1 - p))
    set g : Y → ℝ := fun a => ((if a ∈ G then 1 else 0) - p) / σ * ((if a = k then 1 else 0) - π k)
    have hi : ∀ i : Fin K, ∑ y : Fin K → Y, (∏ j, π (y j)) * g (y i) = ∑ a, π a * g a := fun i => by
      simpa only [smul_eq_mul] using LeaveOneOutBaseline.sum_prod_smul_apply π hπ1 g i
    have hmean : ∑ a, π a * g a = π k * ((if k ∈ G then 1 else 0) - p) / σ := by
      have hp' : ∑ a, π a * (if a ∈ G then 1 else 0) = p := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_mem, univ_inter]
      have e : ∀ a, π a * g a = (π a * ((if a ∈ G then 1 else 0) - p) *
          (if a = k then 1 else 0) - π k * (π a * (if a ∈ G then 1 else 0) - p * π a)) / σ :=
        fun a => by simp only [g]; ring
      rw [sum_congr rfl fun a _ => e a, ← sum_div, sum_sub_distrib, ← mul_sum, sum_sub_distrib,
        hp', ← mul_sum, hπ1]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    have hsum : ∀ y : Fin K → Y, (∏ i, π (y i)) * (1 / (K : ℝ) * ∑ i,
        ((if y i ∈ G then 1 else 0) - p) / σ * ((if y i = k then 1 else 0) - π k)) =
        1 / (K : ℝ) * ∑ i, (∏ j, π (y j)) * g (y i) := fun y => by
      rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [g]; ring
    rw [sum_congr rfl fun y _ => hsum y, ← mul_sum, sum_comm, sum_congr rfl fun i _ => hi i,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hmean]
    have hn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · -- `arcsin √(19/20) > 5π/12`, since `sin (5π/12)² = (2 + √3)/4 < 19/20`
    have hpi := Real.pi_pos
    have h34 : arcsin √(3 / 4) = Real.pi / 3 := by
      rw [show √(3 / 4 : ℝ) = Real.sin (Real.pi / 3) by
        rw [Real.sin_pi_div_three, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.arcsin_sin (by linarith) (by linarith)
    have h12 : arcsin √(1 / 2) = Real.pi / 4 := by
      rw [show √(1 / 2 : ℝ) = Real.sin (Real.pi / 4) by
        rw [Real.sin_pi_div_four, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]
        have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h2' : 0 < √(2 : ℝ) := by positivity
        field_simp
        linarith]
      exact Real.arcsin_sin (by linarith) (by linarith)
    have hsin : Real.sin (5 * Real.pi / 12) = √2 / 2 * (√3 / 2) + √2 / 2 * (1 / 2) := by
      rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring, Real.sin_add,
        Real.sin_pi_div_four,
        Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h2p : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
    have h3p : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
    have h3lt : √(3 : ℝ) < 9 / 5 := by nlinarith
    have hlt : Real.sin (5 * Real.pi / 12) < √(19 / 20) := by
      rw [hsin, Real.lt_sqrt (by positivity)]
      nlinarith
    have hmono := Real.strictMonoOn_arcsin (a := Real.sin (5 * Real.pi / 12)) (b := √(19 / 20))
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      ⟨by linarith [Real.sqrt_nonneg (19 / 20 : ℝ)], by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by norm_num)⟩ hlt
    rw [Real.arcsin_sin (by linarith) (by linarith)] at hmono
    rw [h34, h12]
    linarith

end Cslib.MachineLearning.NormalizedGroups
