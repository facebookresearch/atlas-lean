/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Trying again until a noisy verifier accepts

A model generates an answer, a noisy verifier checks it, and the model tries again until an answer
is accepted. An answer is right with probability $p$; a check accepts a right answer with
probability $1 - \beta$ and a wrong one with probability $\alpha$. More attempts give more accepted
answers, but not more reliable ones: when an answer is returned with positive probability, it is
right with conditional probability $$c_m = \frac{p (1 - \beta)^m}{p (1 - \beta)^m + (1 - p)
\alpha^m},$$ whatever the number of attempts, where $m$ is the number of independent checks that an
answer must pass. When $0 < p < 1$ and $0 < \alpha < 1 - \beta$, repeating the checks raises $c_m$
strictly, with limit $1$; and for $0 \le p, \alpha, \beta \le 1$ more checks never return an answer
more often. For instance, with $p = \alpha = \beta = 1/10$: $c_1 = 1/2$, $c_2 = 9/10$ and $c_3 =
81/82$.

## Results

* `retry_until_accepted`: for $0 \le p, \alpha, \beta \le 1$ and $N$ independent attempts, each
  checked $m$ times, an answer is returned with probability $1 - (1 - s_m)^N$, where $s_m = p (1 -
  \beta)^m + (1 - p) \alpha^m$ is the probability that an attempt passes the checks, and a right
  answer is returned with probability $c_m$ times that. So more attempts never bring the probability
  of a right answer above $c_m$, which is smaller than $1$ when $\alpha > 0$ and $p < 1$; and a
  stricter check does not return an answer more often.
* `repeated_checks`: if $0 < \alpha < 1 - \beta$ and $0 < p < 1$, then $c_m$ increases strictly to
  $1$, and for $0 < \delta < 1$, $c_m \ge 1 - \delta$ exactly when $m \ge \log\frac{(1 - p)(1 -
  \delta)}{p \delta} / \log\frac{1 - \beta}{\alpha}$. If $0 \le p \le 1$, $\beta \le 1$ and $\alpha
  \ge 1 - \beta$, then $c_m \le p$ for every $m$: such checks do not help.

## Implementation notes

An attempt has the outcome `(r, v) : Bool × (Fin m → Bool)`: `r` says whether the answer is
right, and `v j` is the verdict of the check `j`. Its weight `attemptWeight p α β m (r, v)` is the
product of the probability of `r` and of the probabilities of the verdicts. `N` independent
attempts have the outcomes `x : Fin N → Bool × (Fin m → Bool)` and the product weights, and
`trialsProb p α β m N E` is the probability of an event `E`. An attempt is `accepted` when all
its checks accept; `returned N` says that some attempt is accepted, and `returnedRight N` that
the first accepted attempt is right. The probabilities `s_m` and `c_m` are `passProb` and
`rightGivenPass`.

Proof ideas. The law of `N + 1` attempts splits into the first attempt and the law of the others.
If the first attempt is accepted, it decides; otherwise the others do. This gives the recursions
$P_{N+1} = s_m + (1 - s_m) P_N$ and $R_{N+1} = p (1 - \beta)^m + (1 - s_m) R_N$ for the two
probabilities, whose solutions are $1 - (1 - s_m)^N$ and
$p (1 - \beta)^m \sum_{k < N} (1 - s_m)^k$. For the checks,
$c_m = 1 / (1 + \frac{1 - p}{p} (\alpha / (1 - \beta))^m)$.

## References

* [S. Kulal, P. Pasupat, K. Chandra, M. Lee, O. Padon, A. Aiken and P. Liang, *SPoC: search-based
  pseudocode to code*][kulal2019spoc] (not read; unverified)
* [M. Chen et al., *Evaluating large language models trained on code*][chen2021evaluating], Section
  2.1 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.RetryUntilAccepted

open Finset Filter Topology

/-! ### The law of the attempts -/

/-- **Probability that one check of a noisy verifier accepts an answer.** For real numbers $\alpha$
and $\beta$, a check accepts a right answer with probability $1 - \beta$ and a wrong answer with
probability $\alpha$; these are probabilities when $\alpha, \beta \in [0, 1]$.

Source: introduced here. -/
def checkProb (α β : ℝ) (r : Bool) : ℝ := if r then 1 - β else α

/-- **Weight of one checked attempt.** Let $p, \alpha, \beta \in \mathbb{R}$ and $m \in \mathbb{N}$.
An attempt has the outcome $(r, v)$: $r$ says whether its answer is right, and $v_j$, for $j < m$,
whether check $j$ accepts it. Let $q_r = 1 - \beta$ when $r$ says right and $q_r = \alpha$
otherwise. The weight of $(r, v)$ is $$w(r, v) = a_r \prod_{j < m} b_j,$$ where $a_r = p$ when $r$
says right and $a_r = 1 - p$ otherwise, and $b_j = q_r$ when $v_j$ says accept and $b_j = 1 - q_r$
otherwise; an empty product is $1$. For $p, \alpha, \beta \in [0, 1]$ it is the probability of $(r,
v)$ when the answer is right with probability $p$ and the $m$ checks are independent.

Source: introduced here. -/
def attemptWeight (p α β : ℝ) (m : ℕ) (x : Bool × (Fin m → Bool)) : ℝ :=
  (if x.1 then p else 1 - p) *
    ∏ j, (if x.2 j then checkProb α β x.1 else 1 - checkProb α β x.1)

/-- **Acceptance of a checked attempt.** An attempt whose $m$ checks give the verdicts $v_0, \dots,
v_{m-1}$ is accepted when every verdict says accept. With $m = 0$ every attempt is accepted.

Source: introduced here. -/
def accepted {m : ℕ} (x : Bool × (Fin m → Bool)) : Bool := decide (∀ j, x.2 j = true)

/-- **Some attempt is accepted.** For $N$ checked attempts with outcomes $x_0, \dots, x_{N-1}$, an
answer is returned when some $x_i$ is accepted, that is, all its checks accept. With $N = 0$ no
answer is returned.

Source: introduced here. -/
def returned {m : ℕ} : (N : ℕ) → (Fin N → Bool × (Fin m → Bool)) → Bool
  | 0, _ => false
  | N + 1, x => accepted (x 0) || returned N (Fin.tail x)

/-- **The first accepted attempt is right.** For $N$ checked attempts with outcomes $x_0, \dots,
x_{N-1}$, scanned in this order, the event holds when some attempt is accepted (all its checks
accept) and the first accepted attempt has a right answer. It does not hold when no attempt is
accepted, in particular when $N = 0$.

Source: introduced here. -/
def returnedRight {m : ℕ} : (N : ℕ) → (Fin N → Bool × (Fin m → Bool)) → Bool
  | 0, _ => false
  | N + 1, x => if accepted (x 0) then (x 0).1 else returnedRight N (Fin.tail x)

/-- **Probability of an event for independent checked attempts.** Let $p, \alpha, \beta \in
\mathbb{R}$ and $m \in \mathbb{N}$. An attempt has the outcome $(r, v)$: $r$ says whether its answer
is right, and $v_j$, for $j < m$, whether check $j$ accepts it. Let $q_r = 1 - \beta$ when $r$ says
right and $q_r = \alpha$ otherwise. Let $w(r, v) = a_r \prod_{j < m} b_j$, where $a_r = p$ when $r$
says right and $1 - p$ otherwise, and $b_j = q_r$ when $v_j$ says accept and $1 - q_r$ otherwise.
For $N \in \mathbb{N}$ and an event $E$ on the outcomes $x = (x_0, \dots, x_{N-1})$ of $N$ attempts,
$$P_N(E) = \sum_x \Bigl(\prod_{i < N} w(x_i)\Bigr) \mathbf{1}[x \in E],$$ the sum over all outcomes.
For $p, \alpha, \beta \in [0, 1]$ it is the probability of $E$ when the attempts are independent.

Source: introduced here. -/
noncomputable def trialsProb (p α β : ℝ) (m N : ℕ) (E : (Fin N → Bool × (Fin m → Bool)) → Bool) :
    ℝ :=
  ∑ x, (∏ i, attemptWeight p α β m (x i)) * (if E x then 1 else 0)

/-- **Probability that an attempt passes m checks.** For $p, \alpha, \beta \in \mathbb{R}$ and $m
\in \mathbb{N}$, $$s_m = p (1 - \beta)^m + (1 - p) \alpha^m,$$ with $x^0 = 1$. For $p, \alpha, \beta
\in [0, 1]$ it is the probability that an answer right with probability $p$ passes $m$ independent
checks, each accepting a right answer with probability $1 - \beta$ and a wrong one with probability
$\alpha$.

Source: introduced here. -/
def passProb (p α β : ℝ) (m : ℕ) : ℝ := p * (1 - β) ^ m + (1 - p) * α ^ m

/-- **Share of right answers among those that pass m checks.** For $p, \alpha, \beta \in \mathbb{R}$
and $m \in \mathbb{N}$, $$c_m = \frac{p (1 - \beta)^m}{p (1 - \beta)^m + (1 - p) \alpha^m},$$ read
as $0$ when the denominator is $0$, with $x^0 = 1$.

Source: introduced here. -/
noncomputable def rightGivenPass (p α β : ℝ) (m : ℕ) : ℝ := p * (1 - β) ^ m / passProb p α β m

/-! ### Sums over sequences of attempts -/

-- A sum against the product weights over `N + 1` attempts splits at the first attempt.
private lemma sum_cons {X : Type*} [Fintype X] (w : X → ℝ) (N : ℕ) (g : (Fin (N + 1) → X) → ℝ) :
    ∑ x : Fin (N + 1) → X, (∏ i, w (x i)) * g x =
      ∑ a, w a * ∑ y : Fin N → X, (∏ i, w (y i)) * g (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ => X)).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_sum, mul_assoc]

-- The weight of `m` checks that all accept: `q^m`.
private lemma sum_checks_all (q : ℝ) (m : ℕ) :
    ∑ v : Fin m → Bool, (∏ j, (if v j then q else 1 - q)) *
      (if (∀ j, v j = true) then 1 else 0) = q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := sum_cons (fun b : Bool => if b then q else 1 - q) m
      (fun v => if (∀ j, v j = true) then 1 else 0)
    rw [h, Fintype.sum_bool]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, true_and, ite_true, ih,
      Bool.false_eq_true, false_and, ite_false, mul_zero, sum_const_zero, add_zero, pow_succ]
    ring

private lemma sum_checks (q : ℝ) (m : ℕ) :
    ∑ v : Fin m → Bool, ∏ j, (if v j then q else 1 - q) = 1 := by
  have h := (Fintype.sum_pow (fun b : Bool => if b then q else 1 - q) m).symm
  rw [h, Fintype.sum_bool]
  simp

variable {p α β : ℝ} {m : ℕ}

-- One attempt: total mass `1`.
private lemma sum_attemptWeight (p α β : ℝ) (m : ℕ) : ∑ x, attemptWeight p α β m x = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [attemptWeight, ite_true, Bool.false_eq_true, ite_false, ← mul_sum]
  rw [sum_checks, sum_checks]
  ring

-- One attempt: it is accepted with probability `passProb`.
private lemma sum_attemptWeight_accepted (p α β : ℝ) (m : ℕ) :
    ∑ x, attemptWeight p α β m x * (if accepted x then 1 else 0) = passProb p α β m := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [attemptWeight, accepted, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false,
    mul_assoc, ← mul_sum]
  rw [sum_checks_all, sum_checks_all]
  simp [passProb, checkProb]

-- One attempt: it is accepted and right with probability `p (1 - β)^m`.
private lemma sum_attemptWeight_acceptedRight (p α β : ℝ) (m : ℕ) :
    ∑ x, attemptWeight p α β m x * (if accepted x then (if x.1 then 1 else 0) else 0) =
      p * (1 - β) ^ m := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 : ∀ v : Fin m → Bool, attemptWeight p α β m (false, v) *
      (if accepted (false, v) then (if (false, v).1 then (1 : ℝ) else 0) else 0) = 0 :=
    fun v => by simp
  simp only [h0, sum_const_zero, add_zero]
  simp only [attemptWeight, accepted, decide_eq_true_eq, ite_true, mul_assoc, ← mul_sum]
  rw [sum_checks_all]
  simp [checkProb]

-- An event of `N + 1` attempts that is decided by the first attempt or else by the others.
private lemma trialsProb_succ (p α β : ℝ) (m N : ℕ)
    (E' : (Fin (N + 1) → Bool × (Fin m → Bool)) → Bool) (E : (Fin N → Bool × (Fin m → Bool)) → Bool)
    (f g : Bool × (Fin m → Bool) → ℝ)
    (h : ∀ a y, (if E' (Fin.cons a y) then (1 : ℝ) else 0) = f a + g a * (if E y then 1 else 0)) :
    trialsProb p α β m (N + 1) E' = ∑ a, attemptWeight p α β m a * f a +
      (∑ a, attemptWeight p α β m a * g a) * trialsProb p α β m N E := by
  unfold trialsProb
  rw [sum_cons]
  have htot : ∑ y : Fin N → Bool × (Fin m → Bool), ∏ i, attemptWeight p α β m (y i) = 1 := by
    rw [← Fintype.sum_pow, sum_attemptWeight, one_pow]
  have hy : ∀ a, ∑ y : Fin N → Bool × (Fin m → Bool), (∏ i, attemptWeight p α β m (y i)) *
      (if E' (Fin.cons a y) then (1 : ℝ) else 0) = f a + g a *
        ∑ y : Fin N → Bool × (Fin m → Bool), (∏ i, attemptWeight p α β m (y i)) *
          (if E y then 1 else 0) := fun a => by
    simp only [h, mul_add, sum_add_distrib]
    rw [← sum_mul, htot, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun y _ => by ring
  simp only [hy, mul_add, sum_add_distrib, sum_mul]
  congr 1
  exact sum_congr rfl fun a _ => by ring

private lemma trialsProb_returned (p α β : ℝ) (m N : ℕ) :
    trialsProb p α β m N (returned N) = 1 - (1 - passProb p α β m) ^ N := by
  induction N with
  | zero => simp [trialsProb, returned]
  | succ N ih =>
    rw [trialsProb_succ p α β m N (returned (N + 1)) (returned N)
      (fun a => if accepted a then 1 else 0) (fun a => 1 - if accepted a then 1 else 0)
      (fun a y => by
        simp only [returned, Fin.cons_zero, Fin.tail_cons]
        cases accepted a <;> cases returned N y <;> simp)]
    rw [sum_attemptWeight_accepted, ih]
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_attemptWeight, sum_attemptWeight_accepted]
    ring

private lemma trialsProb_returnedRight (p α β : ℝ) (m N : ℕ) :
    trialsProb p α β m N (returnedRight N) =
      p * (1 - β) ^ m * ∑ k ∈ range N, (1 - passProb p α β m) ^ k := by
  induction N with
  | zero => simp [trialsProb, returnedRight]
  | succ N ih =>
    rw [trialsProb_succ p α β m N (returnedRight (N + 1)) (returnedRight N)
      (fun a => if accepted a then (if a.1 then 1 else 0) else 0)
      (fun a => 1 - if accepted a then 1 else 0)
      (fun a y => by
        simp only [returnedRight, Fin.cons_zero, Fin.tail_cons]
        cases accepted a <;> cases a.1 <;> cases returnedRight N y <;> simp)]
    have hg : ∑ a, attemptWeight p α β m a * (1 - if accepted a then 1 else 0) =
        1 - passProb p α β m := by
      simp only [mul_sub, mul_one, sum_sub_distrib, sum_attemptWeight, sum_attemptWeight_accepted]
    rw [sum_attemptWeight_acceptedRight, ih, hg]
    have key : ∀ x : ℝ, ∑ k ∈ range (N + 1), x ^ k = 1 + x * ∑ k ∈ range N, x ^ k := fun x => by
      rw [sum_range_succ', mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [key]
    ring

/-! ### Retrying until an answer is accepted -/

/-- **Retrying until a noisy verifier accepts.** Let $0 \le p, \alpha, \beta \le 1$ and let $m$
and $N$ be natural numbers. An attempt produces an answer that is right with probability $p$, and
the answer is checked $m$ times independently; each check accepts a right answer with probability
$1 - \beta$ and a wrong one with probability $\alpha$, and the attempt is accepted when all the
checks accept. There are $N$ independent attempts, and the first accepted answer is returned
(none if all the attempts are rejected). Let $s_m = p (1 - \beta)^m + (1 - p) \alpha^m$ and
$c_m = p (1 - \beta)^m / s_m$ (with $c_m = 0$ when $s_m = 0$). Then:

1. the outcomes of one attempt (the correctness of the answer and the $m$ verdicts) have
   nonnegative probabilities that sum to $1$;
2. an answer is returned with probability $1 - (1 - s_m)^N$;
3. the returned answer is right with probability $c_m$ times the probability that an answer is
   returned; so, when an answer is returned with positive probability, it is right with conditional
   probability $c_m$, whatever the number of attempts;
4. the probability that a right answer is returned is at most $c_m$;
5. if $\alpha > 0$ and $p < 1$, then $c_m < 1$;
6. with $m + 1$ checks an answer is returned with at most the probability with $m$ checks: a
   stricter check does not return an answer more often.

Source: for $\alpha = \beta = 0$ and $m \ge 1$, the probability $1 - (1 - p)^N$ of item 2 is the
measure of success within $N$ attempts of [S. Kulal, P. Pasupat, K. Chandra, M. Lee, O. Padon, A.
Aiken and P. Liang, *SPoC: search-based pseudocode to code* (not read; unverified)][kulal2019spoc],
called pass@$N$ in [M. Chen et al., *Evaluating large language models trained on code* (Section 2.1)
(not read; unverified)][chen2021evaluating]. Derived here: the other cases and the other items, with
their proofs. -/
theorem retry_until_accepted (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m N : ℕ) :
    ((∀ x, 0 ≤ attemptWeight p α β m x) ∧ ∑ x, attemptWeight p α β m x = 1) ∧
    trialsProb p α β m N (returned N) = 1 - (1 - passProb p α β m) ^ N ∧
    trialsProb p α β m N (returnedRight N) =
      rightGivenPass p α β m * trialsProb p α β m N (returned N) ∧
    trialsProb p α β m N (returnedRight N) ≤ rightGivenPass p α β m ∧
    (0 < α → p < 1 → rightGivenPass p α β m < 1) ∧
    trialsProb p α β (m + 1) N (returned N) ≤ trialsProb p α β m N (returned N) := by
  have hq0 : 0 ≤ 1 - β := by linarith
  have hq1 : 1 - β ≤ 1 := by linarith
  have hA : 0 ≤ p * (1 - β) ^ m := mul_nonneg hp0 (pow_nonneg hq0 m)
  have hB : ∀ k, 0 ≤ (1 - p) * α ^ k := fun k => mul_nonneg (by linarith) (pow_nonneg hα0 k)
  have hs0 : ∀ k, 0 ≤ passProb p α β k := fun k =>
    add_nonneg (mul_nonneg hp0 (pow_nonneg hq0 k)) (hB k)
  have hs1 : ∀ k, passProb p α β k ≤ 1 := fun k => by
    have h1 := pow_le_one₀ (n := k) hq0 hq1
    have h2 := pow_le_one₀ (n := k) hα0 hα1
    unfold passProb
    nlinarith
  have hret := trialsProb_returned p α β m N
  have hright := trialsProb_returnedRight p α β m N
  -- the returned answer is right with probability `c_m` times the probability of returning one
  have hprod : trialsProb p α β m N (returnedRight N) =
      rightGivenPass p α β m * trialsProb p α β m N (returned N) := by
    rw [hright, hret, rightGivenPass]
    rcases eq_or_ne (passProb p α β m) 0 with h0 | h0
    · have hA0 : p * (1 - β) ^ m = 0 := by
        have := hB m
        unfold passProb at h0
        linarith
      rw [hA0, h0]
      simp
    · have hg := geom_sum_mul (1 - passProb p α β m) N
      field_simp
      linear_combination (-(p * (1 - β) ^ m)) * hg
  have hret01 : 0 ≤ trialsProb p α β m N (returned N) ∧ trialsProb p α β m N (returned N) ≤ 1 := by
    rw [hret]
    have h0 : 0 ≤ 1 - passProb p α β m := by linarith [hs1 m]
    have h1 : 1 - passProb p α β m ≤ 1 := by linarith [hs0 m]
    exact ⟨by linarith [pow_le_one₀ (n := N) h0 h1], by linarith [pow_nonneg h0 N]⟩
  have hc0 : 0 ≤ rightGivenPass p α β m := div_nonneg hA (hs0 m)
  refine ⟨⟨fun x => ?_, sum_attemptWeight p α β m⟩, hret, hprod, ?_, fun hα hp => ?_, ?_⟩
  · -- the weights are nonnegative
    have hc : ∀ r, 0 ≤ checkProb α β r ∧ checkProb α β r ≤ 1 := fun r => by
      cases r <;> simp [checkProb] <;> constructor <;> linarith
    refine mul_nonneg (by split_ifs <;> linarith) (prod_nonneg fun j _ => ?_)
    split_ifs
    · exact (hc _).1
    · linarith [(hc x.1).2]
  · rw [hprod]
    calc rightGivenPass p α β m * trialsProb p α β m N (returned N)
        ≤ rightGivenPass p α β m * 1 := mul_le_mul_of_nonneg_left hret01.2 hc0
      _ = rightGivenPass p α β m := mul_one _
  · -- `c_m = A / (A + B)` with `B > 0`
    have hBpos : 0 < (1 - p) * α ^ m := mul_pos (by linarith) (pow_pos hα m)
    rw [rightGivenPass, div_lt_one (by unfold passProb; linarith)]
    unfold passProb
    linarith
  · -- a stricter check returns an answer less often
    rw [trialsProb_returned, trialsProb_returned]
    have hle : passProb p α β (m + 1) ≤ passProb p α β m := by
      unfold passProb
      have h1 : (1 - β) ^ (m + 1) ≤ (1 - β) ^ m := pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ m)
      have h2 : α ^ (m + 1) ≤ α ^ m := pow_le_pow_of_le_one hα0 hα1 (Nat.le_succ m)
      have := mul_le_mul_of_nonneg_left h1 hp0
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - p)
      linarith
    have h0 : 0 ≤ 1 - passProb p α β m := by linarith [hs1 m]
    have := pow_le_pow_left₀ h0 (by linarith : 1 - passProb p α β m ≤ 1 - passProb p α β (m + 1)) N
    linarith

/-! ### Repeated checks -/

/-- **What repeated checks give.** For real numbers $p$, $\alpha$ and $\beta$ and a natural number
$m$, let $c_m = p (1 - \beta)^m / (p (1 - \beta)^m + (1 - p) \alpha^m)$ (with $c_m = 0$ when the
denominator is $0$), the probability that an answer that passes $m$ checks is right.

1. If $0 < p < 1$ and $0 < \alpha < 1 - \beta$, then $c_m$ is strictly increasing in $m$, it tends
   to $1$, and for every $0 < \delta < 1$ and every $m$, $c_m \ge 1 - \delta$ if and only if
   $m \ge \log\frac{(1 - p)(1 - \delta)}{p \delta} \Big/ \log\frac{1 - \beta}{\alpha}$.
2. If $0 \le p \le 1$, $\beta \le 1$ and $1 - \beta \le \alpha$, then $c_m \le p$ for every $m$.

Source: derived here. -/
theorem repeated_checks (p α β : ℝ) :
    (0 < p → p < 1 → 0 < α → α < 1 - β →
      StrictMono (fun m : ℕ => rightGivenPass p α β m) ∧
      Tendsto (fun m : ℕ => rightGivenPass p α β m) atTop (𝓝 1) ∧
      ∀ δ, 0 < δ → δ < 1 → ∀ m : ℕ, (1 - δ ≤ rightGivenPass p α β m ↔
        Real.log ((1 - p) * (1 - δ) / (p * δ)) / Real.log ((1 - β) / α) ≤ m)) ∧
    (0 ≤ p → p ≤ 1 → β ≤ 1 → 1 - β ≤ α → ∀ m, rightGivenPass p α β m ≤ p) := by
  refine ⟨fun hp0 hp1 hα hαq => ?_, fun hp0 hp1 hβ1 hqα m => ?_⟩
  · set q := 1 - β with hq
    have hq0 : 0 < q := by linarith
    set r := α / q with hr
    have hr0 : 0 < r := div_pos hα hq0
    have hr1 : r < 1 := (div_lt_one hq0).2 hαq
    set K := (1 - p) / p with hK
    have hK0 : 0 < K := div_pos (by linarith) hp0
    -- `c_m = 1 / (1 + K r^m)`
    have key : ∀ m : ℕ, rightGivenPass p α β m = 1 / (1 + K * r ^ m) := fun m => by
      have hqm : 0 < q ^ m := pow_pos hq0 m
      have hden : p * q ^ m + (1 - p) * α ^ m ≠ 0 :=
        (add_pos_of_pos_of_nonneg (mul_pos hp0 hqm)
          (mul_nonneg (by linarith) (pow_nonneg hα.le m))).ne'
      rw [rightGivenPass, passProb, ← hq, hK, hr, div_pow]
      field_simp
    refine ⟨fun m n hmn => ?_, ?_, fun δ hδ0 hδ1 m => ?_⟩
    · simp only [key]
      have := pow_lt_pow_right_of_lt_one₀ hr0 hr1 hmn
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    · have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      have h2 : Tendsto (fun m : ℕ => 1 + K * r ^ m) atTop (𝓝 (1 + K * 0)) :=
        tendsto_const_nhds.add (h.const_mul K)
      rw [mul_zero, add_zero] at h2
      have h3 := h2.inv₀ one_ne_zero
      rw [inv_one] at h3
      simpa only [key, one_div] using h3
    · have ht : 0 < r ^ m := pow_pos hr0 m
      have hlq : 0 < Real.log (q / α) := Real.log_pos ((one_lt_div hα).2 hαq)
      rw [key, le_div_iff₀ (by positivity), div_le_iff₀ hlq]
      have e1 : (1 - δ) * (1 + K * r ^ m) ≤ 1 ↔ r ^ m ≤ δ / ((1 - δ) * K) := by
        rw [le_div_iff₀ (mul_pos (by linarith) hK0)]
        constructor <;> intro h <;> nlinarith
      have e2 : r ^ m ≤ δ / ((1 - δ) * K) ↔
          Real.log (r ^ m) ≤ Real.log (δ / ((1 - δ) * K)) :=
        (Real.log_le_log_iff ht (div_pos hδ0 (mul_pos (by linarith) hK0))).symm
      have e3 : Real.log (r ^ m) = -(m * Real.log (q / α)) := by
        rw [Real.log_pow, hr, show α / q = (q / α)⁻¹ by rw [inv_div], Real.log_inv]
        ring
      have e4 : Real.log (δ / ((1 - δ) * K)) = -Real.log ((1 - p) * (1 - δ) / (p * δ)) := by
        rw [show δ / ((1 - δ) * K) = ((1 - p) * (1 - δ) / (p * δ))⁻¹ by
          rw [inv_div, hK]; field_simp, Real.log_inv]
      rw [e1, e2, e3, e4, neg_le_neg_iff]
  · -- checks whose acceptance rates satisfy `1 - β ≤ α` do not help
    have hq0 : 0 ≤ 1 - β := by linarith
    have hα0 : 0 ≤ α := hq0.trans hqα
    have hA : 0 ≤ p * (1 - β) ^ m := mul_nonneg hp0 (pow_nonneg hq0 m)
    have hB : 0 ≤ (1 - p) * α ^ m := mul_nonneg (by linarith) (pow_nonneg hα0 m)
    rw [rightGivenPass, passProb]
    rcases eq_or_lt_of_le (add_nonneg hA hB) with h0 | hpos
    · rw [← h0, div_zero]
      exact hp0
    · rw [div_le_iff₀ hpos]
      have hpow := pow_le_pow_left₀ hq0 hqα m
      have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 - p))
      nlinarith

end Cslib.MachineLearning.VerifiableRewards.RetryUntilAccepted
