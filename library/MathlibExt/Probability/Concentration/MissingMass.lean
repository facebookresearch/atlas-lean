/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Combinatorics.AP.VanDerWaerdenRatio

/-!
# How much has not been seen after $n$ draws

A model has given $n$ answers, each drawn independently from the same unknown law on finitely many
possible answers. How likely is the next answer to be new? Once the answers are seen, the
probability of a new answer is the total probability of the answers not seen yet, the missing mass.
How well is it known in advance, with no assumption on the law or on the number of possible answers?

Let $p$ be a probability law on a finite set of outcomes: $p_i \ge 0$ and $\sum_i p_i = 1$. A
sequence $x = (x_1, \dots, x_n)$ of $n$ draws, independent and each with the law $p$, has the
probability $\prod_j p(x_j)$; the mean of a function $f$ of the draws is the finite sum
$\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the indicator of an event is its
probability. The missing mass $U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total
probability of the outcomes that do not appear among the draws. Given the draws, $U$ is the
probability that a further independent draw with the law $p$ is new.

* `drawMean`, `missingMass`: the mean over $n$ independent draws and the missing mass.
* `drawMean_unseen`: no outcome of a set $S$ appears with probability $(1 - p(S))^n$, which is at
  most $\prod_{i \in S} (1 - p_i)^n$.
* `drawMean_missingMass`: $\mathbb E U = \sum_i p_i (1 - p_i)^n$, at most $K/(en)$ for $K$ outcomes
  and $n \ge 1$.
* `drawMean_new`: $\mathbb E U$ is the probability that the draw $n + 1$ differs from the first $n$.
* `variance_missingMass`: the exact variance of $U$, which is at most $\sum_i p_i^2 q_i (1 - q_i)$
  with $q_i = (1 - p_i)^n$, and at most $1/(en)$ for $n \ge 1$, whatever the law and the number of
  outcomes; `variance_missingMass_uniform`: its value for the uniform law.
* `drawMean_exp_le`, `drawMean_tail_le`: for $0 \le \lambda < n$,
  $\mathbb E\, e^{\lambda (U - \mathbb E U)} \le \exp(\lambda^2/(2e(n - \lambda)))$; for $n \ge 1$
  and $t \ge 0$, $U \ge \mathbb E U + \sqrt{2t/(en)} + t/n$ has probability at most $e^{-t}$.
* `missingMass_succ_le`: $U$ does not increase when a draw is added, and $\mathbb E U$ does not
  increase with $n$.

For $n = 0$ there is no draw and $U = 1$; the bounds that divide by $n$ assume $n \ge 1$. With one
outcome, $U = 0$ for $n \ge 1$. An outcome with $p_i=0$ adds nothing to $U$. For $t = 0$ the tail
bound is $1$, and for $\lambda = 0$ the moment bound is $1 \le 1$.

**Reading.** For $n \ge 1$ independent draws from the same finite law, the variance of the missing
mass is at most $1/(en)$, and the missing mass exceeds its mean by at least $\sqrt{2t/(en)} + t/n$
with probability at most $e^{-t}$, whatever the law and the number of outcomes.

**Not claimed:** how to estimate the mean from the draws, a lower tail of exponential type,
infinitely many outcomes, draws that depend on each other.

## References

* D. McAllester and L. Ortiz, *Concentration inequalities for the missing mass and for histogram
  rule error*, Journal of Machine Learning Research 4 (2003), 895–911, Lemma 5, p. 901, Section 6,
  p. 903, and Section 7, pp. 904–905.
* J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press, 2020, Appendix
  A.4 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Concentration.MissingMass

open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}

/-- **Mean over independent draws.** For real weights $p$ on a finite set of outcomes, a number $n$
of draws and a real function $f$ of the sequences $x = (x_1, \dots, x_n)$ of outcomes,

$$\mathbb E f = \sum_x \prod_j p(x_j)\, f(x).$$

When $p$ is a probability law, it is the mean of $f$ over $n$ independent draws with the law $p$,
and for the indicator of an event it is the probability of the event.

Source: introduced here. -/
noncomputable def drawMean (p : α → ℝ) (n : ℕ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x : Fin n → α, (∏ j, p (x j)) * f x

/-- **Missing mass.** For real weights $p$ on a finite set of outcomes and a sequence
$x = (x_1, \dots, x_n)$ of outcomes,

$$U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i.$$

When $p$ is a probability law, it is the total probability of the outcomes that do not appear in
$x$; given the draws, it is the probability that a further independent draw with the law $p$ is new.
For $n = 0$ it is $\sum_i p_i$.

Source: For probability weights, the missing mass of D. McAllester and L. Ortiz, *Concentration
inequalities for the missing mass and for histogram rule error*, Journal of Machine Learning
Research 4, 2003 (not read; unverified). The extension to real weights is used here. -/
noncomputable def missingMass (p : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ ∀ j, x j ≠ i), p i

omit [DecidableEq α] in
/-- A product over the draws has the power of a single mean as its mean. -/
private theorem drawMean_prod (n : ℕ) (h : α → ℝ) :
    drawMean p n (fun x ↦ ∏ j, h (x j)) = (∑ a, p a * h a) ^ n := by
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun x _ ↦ (prod_mul_distrib).symm

omit [DecidableEq α] in
/-- The weights of the sequences of draws sum to one. -/
private theorem drawMean_one (hp1 : ∑ i, p i = 1) (n : ℕ) : drawMean p n (fun _ ↦ 1) = 1 := by
  have h := drawMean_prod (p := p) n (fun _ ↦ 1)
  simp only [prod_const_one, mul_one, hp1, one_pow] at h
  exact h

omit [DecidableEq α] in
private theorem drawMean_add (n : ℕ) (f g : (Fin n → α) → ℝ) :
    drawMean p n (fun x ↦ f x + g x) = drawMean p n f + drawMean p n g := by
  simp [drawMean, mul_add, sum_add_distrib]

omit [DecidableEq α] in
private theorem drawMean_mul_left (n : ℕ) (c : ℝ) (f : (Fin n → α) → ℝ) :
    drawMean p n (fun x ↦ c * f x) = c * drawMean p n f := by
  simp only [drawMean, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

omit [DecidableEq α] in
private theorem drawMean_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → (Fin n → α) → ℝ) :
    drawMean p n (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, drawMean p n (f i) := by
  simp only [drawMean, mul_sum]
  exact sum_comm

omit [DecidableEq α] in
private theorem drawMean_mono (hp0 : ∀ i, 0 ≤ p i) (n : ℕ) {f g : (Fin n → α) → ℝ}
    (h : ∀ x, f x ≤ g x) : drawMean p n f ≤ drawMean p n g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ ↦ hp0 _)

omit [Fintype α] in
/-- The indicator that no draw falls in `S` is a product over the draws. -/
private theorem ite_forall_not_mem (S : Finset α) {n : ℕ} (x : Fin n → α) :
    (if ∀ j, x j ∉ S then (1 : ℝ) else 0) = ∏ j, (if x j ∉ S then (1 : ℝ) else 0) := by
  rw [prod_ite_zero, prod_const_one]
  simp

/-- The missing mass as a sum of indicators. -/
private theorem missingMass_eq {n : ℕ} (x : Fin n → α) :
    missingMass p x = ∑ i, p i * (if ∀ j, x j ≠ i then 1 else 0) := by
  rw [missingMass, sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

/-- For `0 ≤ q ≤ 1` and `l < n`, `q (1 - q)^n e^{l q} ≤ e^{-1}/(n - l)`. -/
private theorem mul_pow_mul_exp_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} {l : ℝ}
    (hl : l < n) : q * (1 - q) ^ n * exp (l * q) ≤ exp (-1) / (n - l) := by
  have hnl : 0 < (n : ℝ) - l := sub_pos.2 hl
  have h1 : (1 - q) ^ n ≤ exp (-(n * q)) := by
    calc (1 - q) ^ n ≤ exp (-q) ^ n :=
          pow_le_pow_left₀ (sub_nonneg.2 hq1) (one_sub_le_exp_neg q) n
      _ = exp (-(n * q)) := by rw [← exp_nat_mul]; ring_nf
  have h2 := mul_exp_neg_le_exp_neg_one (((n : ℝ) - l) * q)
  rw [le_div_iff₀ hnl]
  calc q * (1 - q) ^ n * exp (l * q) * (n - l) ≤ q * exp (-(n * q)) * exp (l * q) * (n - l) := by
        gcongr
    _ = ((n : ℝ) - l) * q * exp (-(((n : ℝ) - l) * q)) := by
        rw [mul_assoc q, ← exp_add]; ring_nf
    _ ≤ exp (-1) := h2

/-- For `s ≥ 0`, `e^s - 1 - s ≤ (s^2/2) e^s`, term by term in the exponential series. -/
private theorem exp_sub_one_sub_le {s : ℝ} (hs : 0 ≤ s) : exp s - 1 - s ≤ s ^ 2 / 2 * exp s := by
  have h := NormedSpace.expSeries_div_hasSum_exp s
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 : HasSum (fun k ↦ s ^ (k + 2) / (k + 2).factorial) (exp s - 1 - s) := by
    have := (hasSum_nat_add_iff' 2).mpr h
    simpa [Finset.sum_range_succ, sub_sub] using this
  have h3 : HasSum (fun k ↦ s ^ 2 / 2 * (s ^ k / k.factorial)) (s ^ 2 / 2 * exp s) :=
    h.mul_left _
  refine hasSum_le (fun k ↦ ?_) h2 h3
  have hf : (2 * k.factorial : ℝ) ≤ (k + 2).factorial := by
    have : 2 * k.factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    exact_mod_cast this
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [show s ^ 2 / 2 * (s ^ k / k.factorial) = s ^ (k + 2) / (2 * k.factorial) by ring]
  exact div_le_div_of_nonneg_left (pow_nonneg hs _) (by positivity) hf

/-- The exponential of a multiple of the missing mass as a product over the outcomes. -/
private theorem exp_mul_missingMass (l : ℝ) {n : ℕ} (x : Fin n → α) :
    exp (l * missingMass p x) =
      ∏ i, (1 + (exp (l * p i) - 1) * (if ∀ j, x j ≠ i then 1 else 0)) := by
  rw [missingMass_eq, mul_sum, exp_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- **For $n$ independent draws with a law $p$ on finitely many outcomes, no outcome of a set $S$
appears with probability $(1 - p(S))^n$, which is at most $\prod_{i \in S} (1 - p_i)^n$.** Let $p$
be a probability law on a finite set of outcomes: $p_i \ge 0$ and $\sum_i p_i = 1$. A sequence
$x = (x_1, \dots, x_n)$ of $n$ draws, independent and each with the law $p$, has the probability
$\prod_j p(x_j)$; the mean of a function $f$ of the draws is the finite sum
$\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the indicator of an event is its
probability. The missing mass $U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total
probability of the outcomes that do not appear among the draws. Then for every set $S$ of outcomes:

1. the probability that no draw is in $S$ is $(1 - \sum_{i \in S} p_i)^n$;
2. $(1 - \sum_{i \in S} p_i)^n \le \prod_{i \in S} (1 - p_i)^n$.

Source: Item 1 is the independent-draw formula. Its singleton case and the negative dependence of
the unseen indicators underlying item 2 are used by D. McAllester and L. Ortiz, *Concentration
inequalities for the missing mass and for histogram rule error*, Journal of Machine Learning
Research 4, 2003 (not read; unverified). The direct finite product argument is given here. -/
theorem drawMean_unseen (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) (S : Finset α) :
    drawMean p n (fun x ↦ if ∀ j, x j ∉ S then 1 else 0) = (1 - ∑ i ∈ S, p i) ^ n ∧
      (1 - ∑ i ∈ S, p i) ^ n ≤ ∏ i ∈ S, (1 - p i) ^ n := by
  refine ⟨?_, ?_⟩
  · simp only [ite_forall_not_mem S]
    rw [drawMean_prod n (fun a ↦ if a ∉ S then (1 : ℝ) else 0)]
    congr 1
    have hc : ∑ a, p a * (if a ∉ S then (1 : ℝ) else 0) = ∑ a ∈ Sᶜ, p a := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      congr 1
      ext a
      simp
    rw [hc]
    linarith [sum_compl_add_sum S p]
  · have hle : ∀ i, p i ≤ 1 := fun i ↦ hp1 ▸ single_le_sum (fun j _ ↦ hp0 j) (mem_univ i)
    have hS : ∑ i ∈ S, p i ≤ 1 := hp1 ▸ sum_le_univ_sum_of_nonneg hp0
    rw [prod_pow]
    exact pow_le_pow_left₀ (sub_nonneg.2 hS)
      (Erdos138.one_sub_sum_le_prod_one_sub S p (fun i _ ↦ hp0 i) (fun i _ ↦ hle i)) n

/-- **For $n$ independent draws with a law $p$ on $K$ outcomes, the mean of the missing mass is
$\sum_i p_i (1 - p_i)^n$, and for $n \ge 1$ it is at most $K/(en)$.** Let $p$ be a probability law
on a finite set of outcomes: $p_i \ge 0$ and $\sum_i p_i = 1$. A sequence $x = (x_1, \dots, x_n)$ of
$n$ draws, independent and each with the law $p$, has the probability $\prod_j p(x_j)$; the mean of
a function $f$ of the draws is the finite sum $\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the
mean of the indicator of an event is its probability. The missing mass
$U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total probability of the outcomes that do
not appear among the draws. Then

1. $\mathbb E U = \sum_i p_i (1 - p_i)^n$;
2. if $n \ge 1$, $\mathbb E U \le K/(en)$, where $K$ is the number of outcomes.

Source: Item 1 is the usual missing-mass mean from the unseen probabilities in D. McAllester and L.
Ortiz, *Concentration inequalities for the missing mass and for histogram rule error*, Journal of
Machine Learning Research 4, 2003 (not read; unverified). Item 2 follows here by bounding each term
by $1/(en)$. -/
theorem drawMean_missingMass (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    drawMean p n (missingMass p) = ∑ i, p i * (1 - p i) ^ n ∧
      (1 ≤ n → drawMean p n (missingMass p) ≤ Fintype.card α / (exp 1 * n)) := by
  have hmean : drawMean p n (missingMass p) = ∑ i, p i * (1 - p i) ^ n := by
    rw [show (missingMass p : (Fin n → α) → ℝ) = fun x ↦
        ∑ i, p i * (if ∀ j, x j ≠ i then 1 else 0) from funext missingMass_eq,
      drawMean_sum univ n (fun i x ↦ p i * (if ∀ j, x j ≠ i then 1 else 0))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [drawMean_mul_left]
    have h := (drawMean_unseen hp0 hp1 n {i}).1
    simp only [mem_singleton, sum_singleton] at h
    rw [← h]
  refine ⟨hmean, fun hn ↦ ?_⟩
  have hle : ∀ i, p i ≤ 1 := fun i ↦ hp1 ▸ single_le_sum (fun j _ ↦ hp0 j) (mem_univ i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hmean]
  calc ∑ i, p i * (1 - p i) ^ n ≤ ∑ _i : α, exp (-1) / ((n : ℝ) - 0) := sum_le_sum fun i _ ↦ by
        simpa using mul_pow_mul_exp_le (hp0 i) (hle i) (l := 0) hn'
    _ = Fintype.card α / (exp 1 * n) := by
        rw [sum_const, card_univ, nsmul_eq_mul, sub_zero, exp_neg]
        field_simp

/-- **For $n + 1$ independent draws with a law $p$ on finitely many outcomes, the probability that
the draw $n + 1$ differs from the first $n$ draws is the mean of the missing mass of the first
$n$.** For real weights $p$ on a finite set, write $P$ for the sum of the weights $\prod_j p(x_j)$
over the sequences in an event and $\mathbb E$ for the corresponding weighted sum of function
values. Then

$$P(x_{n+1} \notin \{x_1, \dots, x_n\}) = \mathbb E\, U(x_1, \dots, x_n),$$

where $U$ is the sum of the weights of the outcomes absent from the first $n$ draws. Only for
probability weights are these sums interpreted as probabilities and expectations.

Source: The interpretation of the missing mass as the probability that the next independent draw is
new is used by D. McAllester and L. Ortiz, *Concentration inequalities for the missing mass and for
histogram rule error*, Journal of Machine Learning Research 4, 2003 (not read; unverified). For
$n=1$ and the uniform law on $N$ outcomes, the resulting probability $1-1/N$ is the complement of
the two-sample collision probability: J. Katz and Y. Lindell, *Introduction to Modern Cryptography*,
3rd ed., CRC Press, 2020, Appendix A.4 (not read; unverified). Derived here: the finite-sum identity
for arbitrary real weights. -/
theorem drawMean_new (n : ℕ) :
    drawMean p (n + 1) (fun x ↦ if ∀ j : Fin n, x j.castSucc ≠ x (Fin.last n) then 1 else 0) =
      drawMean p n (missingMass p) := by
  unfold drawMean
  rw [← (Fin.snocEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, missingMass_eq, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  ring

/-- **For $n$ independent draws with a law $p$ on finitely many outcomes, the variance of the
missing mass is at most $\sum_i p_i^2 q_i (1 - q_i)$ with $q_i = (1 - p_i)^n$, which is at most
$1/(en)$ for $n \ge 1$, whatever the number of outcomes.** Let $p$ be a probability law on a finite
set of outcomes: $p_i \ge 0$ and $\sum_i p_i = 1$. A sequence $x = (x_1, \dots, x_n)$ of $n$ draws,
independent and each with the law $p$, has the probability $\prod_j p(x_j)$; the mean of a function
$f$ of the draws is the finite sum $\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the
indicator of an event is its probability. The missing mass
$U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total probability of the outcomes that do
not appear among the draws. Let $q_i = (1 - p_i)^n$, the probability that the outcome $i$ does not
appear. Then the variance of $U$ is

$$\mathbb E (U - \mathbb E U)^2 = \sum_i p_i^2 (q_i - q_i^2)
  {} + \sum_{i \ne j} p_i p_j \bigl((1 - p_i - p_j)^n - q_i q_j\bigr).$$

It is at most $\sum_i p_i^2 q_i (1 - q_i)$, and for $n \ge 1$ this sum is at most $1/(en)$.

Source: items 2 and 3, the bound of the variance by $\sum_i p_i^2 q_i (1 - q_i)$ and the bound
$1/(en)$ for $n \ge 1$, are in D. McAllester and L. Ortiz, *Concentration inequalities for the
missing mass and for histogram rule error*, Journal of Machine Learning Research 4 (2003), 895–911,
Section 6, p. 903. Derived here: item 1, the exact variance, with its proof. -/
theorem variance_missingMass (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    drawMean p n (fun x ↦ (missingMass p x - drawMean p n (missingMass p)) ^ 2) =
        ∑ i, p i ^ 2 * ((1 - p i) ^ n - (1 - p i) ^ (2 * n)) +
          ∑ i, ∑ j ∈ univ.erase i,
            p i * p j * ((1 - p i - p j) ^ n - (1 - p i) ^ n * (1 - p j) ^ n) ∧
      drawMean p n (fun x ↦ (missingMass p x - drawMean p n (missingMass p)) ^ 2) ≤
        ∑ i, p i ^ 2 * (1 - p i) ^ n * (1 - (1 - p i) ^ n) ∧
      (1 ≤ n → ∑ i, p i ^ 2 * (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤ 1 / (exp 1 * n)) := by
  have hle : ∀ i, p i ≤ 1 := fun i ↦ hp1 ▸ single_le_sum (fun j _ ↦ hp0 j) (mem_univ i)
  set m := drawMean p n (missingMass p) with hm_def
  have hind : ∀ (i j : α) (x : Fin n → α),
      (if ∀ k, x k ≠ i then (1 : ℝ) else 0) * (if ∀ k, x k ≠ j then (1 : ℝ) else 0) =
        if ∀ k, x k ∉ ({i, j} : Finset α) then 1 else 0 := by
    intro i j x
    simp only [mem_insert, mem_singleton, not_or, forall_and]
    split_ifs <;> simp_all
  have hpair : ∀ i j, drawMean p n (fun x ↦ (if ∀ k, x k ≠ i then (1 : ℝ) else 0) *
      (if ∀ k, x k ≠ j then (1 : ℝ) else 0)) =
        if i = j then (1 - p i) ^ n else (1 - p i - p j) ^ n := by
    intro i j
    simp only [hind]
    rw [(drawMean_unseen hp0 hp1 n {i, j}).1]
    split_ifs with h
    · subst h
      simp
    · rw [sum_pair h]
      ring_nf
  have hsq : drawMean p n (fun x ↦ missingMass p x ^ 2) = ∑ i, ∑ j,
      p i * p j * (if i = j then (1 - p i) ^ n else (1 - p i - p j) ^ n) := by
    rw [show (fun x ↦ missingMass p x ^ 2) = fun x ↦ ∑ i, ∑ j, p i * p j *
        ((if ∀ k, x k ≠ i then (1 : ℝ) else 0) * (if ∀ k, x k ≠ j then (1 : ℝ) else 0)) from
      funext fun x ↦ by
        rw [missingMass_eq, sq, sum_mul_sum]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring]
    rw [drawMean_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [drawMean_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [drawMean_mul_left, hpair]
  have hvar : drawMean p n (fun x ↦ (missingMass p x - m) ^ 2) =
      drawMean p n (fun x ↦ missingMass p x ^ 2) - m ^ 2 := by
    rw [show (fun x ↦ (missingMass p x - m) ^ 2) = fun x ↦
        missingMass p x ^ 2 + ((-2 * m) * missingMass p x + m ^ 2 * 1) from
      funext fun x ↦ by ring, drawMean_add, drawMean_add, drawMean_mul_left, drawMean_mul_left,
      drawMean_one hp1, ← hm_def]
    ring
  have hmean := (drawMean_missingMass hp0 hp1 n).1
  have hexact : drawMean p n (fun x ↦ (missingMass p x - m) ^ 2) =
      ∑ i, p i ^ 2 * ((1 - p i) ^ n - (1 - p i) ^ (2 * n)) +
        ∑ i, ∑ j ∈ univ.erase i,
          p i * p j * ((1 - p i - p j) ^ n - (1 - p i) ^ n * (1 - p j) ^ n) := by
    rw [hvar, hsq, hm_def, hmean, sq, sum_mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl, pow_mul']
    have h : ∑ j ∈ univ.erase i, (p i * p j *
        (if i = j then (1 - p i) ^ n else (1 - p i - p j) ^ n) -
          p i * (1 - p i) ^ n * (p j * (1 - p j) ^ n)) = ∑ j ∈ univ.erase i,
            p i * p j * ((1 - p i - p j) ^ n - (1 - p i) ^ n * (1 - p j) ^ n) :=
      sum_congr rfl fun j hj ↦ by rw [ite_eq_right (ne_of_mem_erase hj).symm]; ring
    rw [h]
    ring
  have hneg : ∑ i, ∑ j ∈ univ.erase i,
      p i * p j * ((1 - p i - p j) ^ n - (1 - p i) ^ n * (1 - p j) ^ n) ≤ 0 := by
    refine sum_nonpos fun i _ ↦ sum_nonpos fun j hj ↦ ?_
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    have h2 : p i + p j ≤ 1 := by
      rw [← sum_pair hij, ← hp1]
      exact sum_le_univ_sum_of_nonneg hp0
    have h3 : (1 - p i - p j) ^ n ≤ (1 - p i) ^ n * (1 - p j) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith [hp0 i, hp0 j]) n
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp0 i) (hp0 j)) (by linarith)
  refine ⟨hexact, ?_, fun hn ↦ ?_⟩
  · rw [hexact]
    calc _ ≤ ∑ i, p i ^ 2 * ((1 - p i) ^ n - (1 - p i) ^ (2 * n)) + 0 := by gcongr
      _ = _ := by
          rw [add_zero]
          exact sum_congr rfl fun i _ ↦ by rw [pow_mul']; ring
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc ∑ i, p i ^ 2 * (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤
          ∑ i, p i * (exp (-1) / ((n : ℝ) - 0)) := sum_le_sum fun i _ ↦ by
            have hq0 : 0 ≤ (1 - p i) ^ n := pow_nonneg (sub_nonneg.2 (hle i)) n
            have hq1 : (1 - p i) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.2 (hle i)) (by linarith [hp0 i])
            have h := mul_pow_mul_exp_le (hp0 i) (hle i) (l := 0) hn'
            simp only [zero_mul, exp_zero, mul_one] at h
            calc p i ^ 2 * (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤
                  p i * (p i * (1 - p i) ^ n) * 1 := by
                  rw [sq, mul_assoc (p i)]
                  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hp0 i)
                    (mul_nonneg (hp0 i) hq0))
              _ ≤ p i * (exp (-1) / ((n : ℝ) - 0)) := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left h (hp0 i)
      _ = 1 / (exp 1 * n) := by
          rw [← sum_mul, hp1, one_mul, sub_zero, exp_neg]
          field_simp

/-- **For $n$ independent draws with the uniform law on $K \ge 1$ outcomes, the variance of the
missing mass is $(q - q^2)/K + (1 - 1/K)((1 - 2/K)^n - q^2)$ with $q = (1 - 1/K)^n$.** Let
$K \ge 1$, let the $n$ draws be independent and uniform on $K$ outcomes, the mean of a function of
the draws being the finite sum over the sequences of draws weighted by $K^{-n}$, and let $U$ be the
missing mass. With $q = (1 - 1/K)^n$,

$$\mathbb E (U - \mathbb E U)^2 = \frac{q - q^2}{K}
  {} + \Bigl(1 - \frac1K\Bigr) \Bigl(\Bigl(1 - \frac2K\Bigr)^n - q^2\Bigr).$$

Source: derived here. -/
theorem variance_missingMass_uniform {K : ℕ} (hK : 0 < K) (n : ℕ) :
    drawMean (fun _ : Fin K ↦ (1 / K : ℝ)) n (fun x ↦ (missingMass (fun _ ↦ (1 / K : ℝ)) x -
      drawMean (fun _ : Fin K ↦ (1 / K : ℝ)) n (missingMass fun _ ↦ (1 / K : ℝ))) ^ 2) =
      ((1 - 1 / K) ^ n - (1 - 1 / K) ^ (2 * n)) / K +
        (1 - 1 / K) * ((1 - 2 / K) ^ n - (1 - 1 / K) ^ (2 * n)) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hp1 : ∑ _i : Fin K, (1 / K : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [(variance_missingMass (fun _ ↦ by positivity) hp1 n).1]
  simp only [sum_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ _),
    nsmul_eq_mul]
  rw [show (1 : ℝ) - 1 / K - 1 / K = 1 - 2 / K by ring, Nat.cast_sub hK]
  field_simp
  ring

/-- The product step: for `l ≥ 0`, `E e^{l U} ≤ ∏_i (1 + (e^{l p_i} - 1)(1 - p_i)^n)`. -/
private theorem drawMean_exp_mul_le (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) {l : ℝ}
    (hl0 : 0 ≤ l) : drawMean p n (fun x ↦ exp (l * missingMass p x)) ≤
      ∏ i, (1 + (exp (l * p i) - 1) * (1 - p i) ^ n) := by
  have ha : ∀ i, 0 ≤ exp (l * p i) - 1 := fun i ↦ sub_nonneg.2 (one_le_exp (mul_nonneg hl0 (hp0 i)))
  simp only [exp_mul_missingMass, prod_one_add]
  rw [drawMean_sum]
  refine sum_le_sum fun T _ ↦ ?_
  have hT : (fun x : Fin n → α ↦ ∏ i ∈ T, ((exp (l * p i) - 1) * (if ∀ j, x j ≠ i then 1 else 0)))
      = fun x ↦ (∏ i ∈ T, (exp (l * p i) - 1)) * (if ∀ j, x j ∉ T then 1 else 0) := by
    funext x
    rw [prod_mul_distrib, prod_ite_zero, prod_const_one]
    congr 2
    exact propext ⟨fun h j hj ↦ h _ hj j rfl, fun h i hi j hji ↦ h j (hji ▸ hi)⟩
  rw [hT, drawMean_mul_left, (drawMean_unseen hp0 hp1 n T).1, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (drawMean_unseen hp0 hp1 n T).2 (prod_nonneg fun i _ ↦ ha i)

/-- **For $n$ independent draws with a law $p$ on finitely many outcomes and $0 \le \lambda < n$,
the mean of $e^{\lambda (U - \mathbb E U)}$ for the missing mass $U$ is at most
$\exp(\lambda^2/(2e(n - \lambda)))$.** Let $p$ be a probability law on a finite set of outcomes:
$p_i \ge 0$ and $\sum_i p_i = 1$. A sequence $x = (x_1, \dots, x_n)$ of $n$ draws, independent and
each with the law $p$, has the probability $\prod_j p(x_j)$; the mean of a function $f$ of the draws
is the finite sum $\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the indicator of an
event is its probability. The missing mass $U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the
total probability of the outcomes that do not appear among the draws. Then for $0 \le \lambda < n$,

$$\mathbb E\, e^{\lambda (U - \mathbb E U)} \le \exp\Bigl(\frac{\lambda^2}{2e(n - \lambda)}\Bigr).$$

Source: the bound $\log \mathbb E\, e^{\lambda U} \le \lambda\, \mathbb E U + \lambda^2/(2e(n - b))$
for $0 \le \lambda \le b < n$, whose case $b = \lambda$ is this bound, is in D. McAllester and L.
Ortiz, *Concentration inequalities for the missing mass and for histogram rule error*, Journal of
Machine Learning Research 4 (2003), 895–911, Section 7, pp. 904–905, with Lemma 5, p. 901, on
negative association. -/
theorem drawMean_exp_le (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {n : ℕ} {l : ℝ}
    (hl0 : 0 ≤ l) (hln : l < n) :
    drawMean p n (fun x ↦ exp (l * (missingMass p x - drawMean p n (missingMass p)))) ≤
      exp (l ^ 2 / (2 * exp 1 * (n - l))) := by
  have hle : ∀ i, p i ≤ 1 := fun i ↦ hp1 ▸ single_le_sum (fun j _ ↦ hp0 j) (mem_univ i)
  have hnl : 0 < (n : ℝ) - l := sub_pos.2 hln
  have hm := (drawMean_missingMass hp0 hp1 n).1
  have h1 : drawMean p n (fun x ↦ exp (l * (missingMass p x - drawMean p n (missingMass p)))) =
      exp (-(l * drawMean p n (missingMass p))) *
        drawMean p n (fun x ↦ exp (l * missingMass p x)) := by
    rw [← drawMean_mul_left]
    congr 1
    funext x
    rw [← exp_add]
    ring_nf
  have ha : ∀ i, 0 ≤ exp (l * p i) - 1 := fun i ↦ sub_nonneg.2 (one_le_exp (mul_nonneg hl0 (hp0 i)))
  have h2 : ∏ i, (1 + (exp (l * p i) - 1) * (1 - p i) ^ n) ≤
      exp (∑ i, (exp (l * p i) - 1) * (1 - p i) ^ n) := by
    rw [exp_sum]
    refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
    · have := mul_nonneg (ha i) (pow_nonneg (sub_nonneg.2 (hle i)) n)
      linarith
    · linarith [add_one_le_exp ((exp (l * p i) - 1) * (1 - p i) ^ n)]
  have h3 : ∑ i, (exp (l * p i) - 1) * (1 - p i) ^ n - l * drawMean p n (missingMass p) ≤
      l ^ 2 / (2 * exp 1 * (n - l)) := by
    rw [hm, mul_sum, ← sum_sub_distrib]
    calc ∑ i, ((exp (l * p i) - 1) * (1 - p i) ^ n - l * (p i * (1 - p i) ^ n)) ≤
          ∑ i, l ^ 2 / 2 * (p i * (p i * (1 - p i) ^ n * exp (l * p i))) := by
          refine sum_le_sum fun i _ ↦ ?_
          have he := exp_sub_one_sub_le (mul_nonneg hl0 (hp0 i))
          have hq : 0 ≤ (1 - p i) ^ n := pow_nonneg (sub_nonneg.2 (hle i)) n
          calc (exp (l * p i) - 1) * (1 - p i) ^ n - l * (p i * (1 - p i) ^ n) =
                (exp (l * p i) - 1 - l * p i) * (1 - p i) ^ n := by ring
            _ ≤ ((l * p i) ^ 2 / 2 * exp (l * p i)) * (1 - p i) ^ n :=
                mul_le_mul_of_nonneg_right he hq
            _ = _ := by ring
      _ ≤ ∑ i, l ^ 2 / 2 * (p i * (exp (-1) / (n - l))) := by
          refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_pow_mul_exp_le (hp0 i) (hle i) hln) (hp0 i)
      _ = l ^ 2 / (2 * exp 1 * (n - l)) := by
          rw [← mul_sum, ← sum_mul, hp1, one_mul, exp_neg]
          field_simp
  rw [h1]
  calc exp (-(l * drawMean p n (missingMass p))) *
        drawMean p n (fun x ↦ exp (l * missingMass p x)) ≤
        exp (-(l * drawMean p n (missingMass p))) *
          ∏ i, (1 + (exp (l * p i) - 1) * (1 - p i) ^ n) :=
        mul_le_mul_of_nonneg_left (drawMean_exp_mul_le hp0 hp1 n hl0) (exp_pos _).le
    _ ≤ exp (-(l * drawMean p n (missingMass p))) *
          exp (∑ i, (exp (l * p i) - 1) * (1 - p i) ^ n) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (∑ i, (exp (l * p i) - 1) * (1 - p i) ^ n - l * drawMean p n (missingMass p)) := by
        rw [← exp_add]
        ring_nf
    _ ≤ exp (l ^ 2 / (2 * exp 1 * (n - l))) := exp_le_exp.2 h3

/-- **For $n \ge 1$ independent draws with a law $p$ on finitely many outcomes and $t \ge 0$, the
missing mass exceeds its mean by at least $\sqrt{2t/(en)} + t/n$ with probability at most
$e^{-t}$.** Let $p$ be a probability law on a finite set of outcomes: $p_i \ge 0$ and
$\sum_i p_i = 1$. A sequence $x = (x_1, \dots, x_n)$ of $n$ draws, independent and each with the law
$p$, has the probability $\prod_j p(x_j)$; the mean of a function $f$ of the draws is the finite sum
$\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the indicator of an event is its
probability. The missing mass $U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total
probability of the outcomes that do not appear among the draws. Then for $n \ge 1$ and $t \ge 0$,

$$P\Bigl(U \ge \mathbb E U + \sqrt{\frac{2t}{en}} + \frac tn\Bigr) \le e^{-t}.$$

Source: derived here, with its constants and its proof, from the bound on the moment generating
function of D. McAllester and L. Ortiz, *Concentration inequalities for the missing mass and for
histogram rule error*, Journal of Machine Learning Research 4 (2003), 895–911, Section 7, pp.
904–905; their Theorem 12 is a tail bound of the same kind with other constants. -/
theorem drawMean_tail_le (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    drawMean p n (fun x ↦ if drawMean p n (missingMass p) + Real.sqrt (2 * t / (exp 1 * n)) +
      t / n ≤ missingMass p x then 1 else 0) ≤ exp (-t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 0 < exp 1 := exp_pos 1
  set r := Real.sqrt (2 * t / (exp 1 * n)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * t / (exp 1 * n) := Real.sq_sqrt (by positivity)
  have ht' : t = exp 1 * n * r ^ 2 / 2 := by
    rw [hr2]
    field_simp
  have hd : 0 < 1 + exp 1 * r := by positivity
  set l := n * (exp 1 * r) / (1 + exp 1 * r) with hl
  have hl0 : 0 ≤ l := by positivity
  have hln : l < n := by
    rw [hl, div_lt_iff₀ hd]
    nlinarith
  set m := drawMean p n (missingMass p) with hm
  have hind : ∀ x : Fin n → α, (if m + r + t / n ≤ missingMass p x then (1 : ℝ) else 0) ≤
      exp (-(l * (r + t / n))) * exp (l * (missingMass p x - m)) := by
    intro x
    rw [← exp_add]
    split_ifs with h
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  calc drawMean p n (fun x ↦ if m + r + t / n ≤ missingMass p x then 1 else 0) ≤
        drawMean p n (fun x ↦ exp (-(l * (r + t / n))) * exp (l * (missingMass p x - m))) :=
        drawMean_mono hp0 n hind
    _ = exp (-(l * (r + t / n))) * drawMean p n (fun x ↦ exp (l * (missingMass p x - m))) :=
        drawMean_mul_left n _ _
    _ ≤ exp (-(l * (r + t / n))) * exp (l ^ 2 / (2 * exp 1 * (n - l))) :=
        mul_le_mul_of_nonneg_left (drawMean_exp_le hp0 hp1 hl0 hln) (exp_pos _).le
    _ = exp (-t) := by
        rw [← exp_add]
        congr 1
        have hNl : (n : ℝ) - l = n / (1 + exp 1 * r) := by
          rw [hl]
          field_simp
          ring
        rw [hNl, hl, ht']
        field_simp
        ring

/-- **For a law $p$ on finitely many outcomes, adding a draw never increases the missing mass, and
the mean of the missing mass does not increase with the number of draws.** Let $p$ be a probability
law on a finite set of outcomes: $p_i \ge 0$ and $\sum_i p_i = 1$. A sequence
$x = (x_1, \dots, x_n)$ of $n$ draws, independent and each with the law $p$, has the probability
$\prod_j p(x_j)$; the mean of a function $f$ of the draws is the finite sum
$\mathbb E f = \sum_x \prod_j p(x_j)\, f(x)$, and the mean of the indicator of an event is its
probability. The missing mass $U(x) = \sum_{i \notin \{x_1, \dots, x_n\}} p_i$ is the total
probability of the outcomes that do not appear among the draws. Then

1. for every sequence $x$ of $n$ outcomes and every outcome $a$, the missing mass of
   $(x_1, \dots, x_n, a)$ is at most that of $x$;
2. $\mathbb E\, U_{n+1} \le \mathbb E\, U_n$, where $U_n$ is the missing mass of $n$ draws.

Source: derived here. -/
theorem missingMass_succ_le (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (n : ℕ) :
    (∀ (x : Fin n → α) (a : α), missingMass p (Fin.snoc x a : Fin (n + 1) → α) ≤
      missingMass p x) ∧
      drawMean p (n + 1) (missingMass p) ≤ drawMean p n (missingMass p) := by
  have hle : ∀ i, p i ≤ 1 := fun i ↦ hp1 ▸ single_le_sum (fun j _ ↦ hp0 j) (mem_univ i)
  refine ⟨fun x a ↦ ?_, ?_⟩
  · refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hp0 i
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro j hj
    exact hi j.castSucc (by rw [Fin.snoc_castSucc]; exact hj)
  · rw [(drawMean_missingMass hp0 hp1 (n + 1)).1, (drawMean_missingMass hp0 hp1 n).1]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 i)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 (hle i)) n) (by linarith [hp0 i])

end MathlibExt.Probability.Concentration.MissingMass
