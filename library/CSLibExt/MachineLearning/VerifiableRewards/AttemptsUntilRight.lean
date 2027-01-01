/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero
public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import MathlibExt.Algebra.Order.BigOperators.WeightedCauchySchwarzEquality
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# How to sample when only one answer is right

Exactly one of $n$ answers is right, and a checker recognizes it. A model believes that the answer
$y$ is right with probability $p(y)$. It draws answers independently from a law $q$ until the
checker accepts. Which law should it use: its own belief, the most likely answers only, or
something in between?

If $y$ is the right answer, the number of draws until $y$ comes has the geometric law of parameter
$q(y)$, with mean $1/q(y)$. Averaged over the belief, the mean number of attempts is
$E(q) = \sum_y p(y)/q(y)$, for laws $q > 0$.

* `meanAttempts_best`: for a belief $p$, $E(q) \ge (\sum_y \sqrt{p(y)})^2$, with equality exactly
  for $q$ proportional to $\sqrt{p}$. A law $q > 0$ attains the bound only if $p > 0$.
* `powerLaw_attempts`: for a belief $p > 0$ and the law $q_\beta$ proportional to $p^\beta$,
  $E(q_\beta) = \sum_y p(y)^{1-\beta} \sum_y p(y)^\beta$, which depends only on $|\beta - 1/2|$ and
  does not decrease with it. Drawing from the belief ($\beta = 1$) and drawing uniformly
  ($\beta = 0$) both take $n$ attempts on average, and every $\beta \ge 1$ takes at least $n$.
* `memory_bounds`: trying each answer once, in the order of decreasing belief, takes
  $G = \sum_i i\,p_i$ attempts on average, the least over all orders, and
  $2G - 1 \le (\sum_i \sqrt{p_i})^2 \le (1 + 1/2 + \dots + 1/n)\,G$.

**Reading.** For a belief $p > 0$, $q_{1/2}$ minimizes the mean number of independent attempts.
Drawing from the belief is no better on average than drawing uniformly, and the sharper laws
$q_\beta$, $\beta > 1$, are not better either. Nothing is claimed on beliefs that are wrong, on
several right answers, on a bounded number of attempts, or on learning from failures.

## Implementation notes

The ranks in $G$ run from $1$ to $n$. In Lean the index $i$ runs from $0$ to $n - 1$ and corresponds
to rank $i + 1$. Laws are real vectors; $E(q)$ is a finite sum, defined for every $q$, and the
statements assume $q > 0$.

## References

* J. L. Massey, *Guessing and Entropy*, ISIT 1994, p. 204 (not read; unverified).
* E. Arikan, *An Inequality on Guessing and its Application to Sequential Decoding*, IEEE
  Transactions on Information Theory 42(1), 1996, Lemma 1 and equation (5), p. 100, and Section
  II-B, p. 101 (not read; unverified).
* W. H. Press, *Strong profiling is not mathematically optimal for discovering rare malfeasors*,
  Proceedings of the National Academy of Sciences 106, 2009 (not read; unverified).
* W. Huleihel, S. Salamatian and M. Médard, *Guessing with Limited Memory*, ISIT 2017 (not read;
  unverified).
* S. Boztaş, *Comments on ‘An Inequality on Guessing and Its Application to Sequential Decoding’*,
  IEEE Transactions on Information Theory 43(6), 1997, 2062–2063 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.AttemptsUntilRight

open Finset ProbabilityTheory Convexity.StdSimplex

/-- **Mean number of attempts.** For real functions $p$ and $q$ on a set of $n$ answers, let

$$E(q) = \sum_y \frac{p(y)}{q(y)},$$

with $u/0 = 0$. Suppose that exactly one answer is right, that $p$ is a probability, with $p(y)$
the probability that $y$ is the right answer, and that answers are drawn independently from a law
$q > 0$ until the right one comes. Then $1/q(y)$ is the mean number of draws when $y$ is right, and
$E(q)$ is the mean number of draws.

Source: the mean number of independent draws until the right answer, as in W. H. Press, *Strong
profiling is not mathematically optimal for discovering rare malfeasors*, Proceedings of the
National Academy of Sciences 106, 2009 (not read; unverified). -/
noncomputable def meanAttempts {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ y, p y / q y

/-- **Power law of a belief.** For a real function $p$ on a set of $n$ answers and a real number
$\beta$, the power law of $p$ with exponent $\beta$ is

$$q_\beta(y) = \frac{p(y)^\beta}{\sum_z p(z)^\beta},$$

with $u/0 = 0$, and with the conventions of real powers $0^0 = 1$, $0^\beta = 0$ for $\beta \ne 0$
and $u^\beta = |u|^\beta \cos(\pi\beta)$ for $u < 0$. The exponent $\beta$ is the inverse of a
temperature.

Source: normalized powers of a probability law occur in W. Huleihel, S. Salamatian and M. Médard,
*Guessing with Limited Memory*, ISIT 2017 (not read; unverified). The notation here allows arbitrary
real inputs and exponents. -/
noncomputable def powerLaw {n : ℕ} (p : Fin n → ℝ) (β : ℝ) : Fin n → ℝ :=
  normalizeWeightsOrZero fun y => p y ^ β

-- The power law, written as a quotient.
private lemma powerLaw_apply {n : ℕ} (p : Fin n → ℝ) (β : ℝ) (y : Fin n) :
    powerLaw p β y = p y ^ β / ∑ z, p z ^ β :=
  normalizeWeightsOrZero_eq_div _ y

/-! ### The best law -/

/-- **Let $q > 0$ be a law on $n$ answers and let $E(q) = \sum_y p(y)/q(y)$. If $p$ is the law of
the right answer, $E(q)$ is the mean number of independent draws from $q$ until the right answer
comes; if $p \ge 0$, then $E(q) \ge (\sum_y \sqrt{p(y)})^2$, and if moreover $p \ne 0$, equality
holds exactly for $q = \sqrt{p} / \sum_z \sqrt{p(z)}$.** Let $p$ and $q$ be real functions on a set
of $n$ answers with $q(y) > 0$ for every $y$ and $\sum_y q(y) = 1$. For $0 < r \le 1$ let $g_r$ be
the law of the number of independent trials of success probability $r$ up to the first success:
$g_r(0) = 0$ and $g_r(d) = r(1 - r)^{d-1}$ for $d \ge 1$. Then:

1. $\sum_{d \ge 0} d \sum_y p(y)\, g_{q(y)}(d) = E(q)$, the series converging; when $p$ is a
   probability, the left side is the mean of the mixture of the laws $g_{q(y)}$ with the weights
   $p(y)$;
2. if $p(y) \ge 0$ for every $y$, then $(\sum_y \sqrt{p(y)})^2 \le E(q)$;
3. if $p(y) \ge 0$ for every $y$ and $p \ne 0$, then $E(q) = (\sum_y \sqrt{p(y)})^2$ exactly when
   $q(y) = \sqrt{p(y)} / \sum_z \sqrt{p(z)}$ for every $y$.

Since $q > 0$, equality in item 3 is possible only if $p(y) > 0$ for every $y$; otherwise the bound
is not attained.

Source: for a belief $p > 0$, item 2 and the equality in item 3 for $q$ proportional to $\sqrt p$,
that is, that the mean number of draws is least, equal to $(\sum_y \sqrt{p(y)})^2$, when $q$ is
proportional to $\sqrt p$, are in W. H. Press, *Strong profiling is not mathematically optimal for
discovering rare malfeasors*, Proceedings of the National Academy of Sciences 106, 2009 (not read;
unverified). Derived here: item 1, the uniqueness in item 3 and the beliefs with zeros, with their
proofs. The mean number of guesses needed to find the right answer is the subject of J. L. Massey,
*Guessing and Entropy*, ISIT 1994 (not read; unverified) and E. Arikan, *An Inequality on Guessing
and its Application to Sequential Decoding*, IEEE Transactions on Information Theory 42, 1996 (not
read; unverified). -/
theorem meanAttempts_best {n : ℕ} {p q : Fin n → ℝ} (hq : ∀ y, 0 < q y)
    (hq1 : ∑ y, q y = 1) :
    HasSum (fun d : ℕ => (d : ℝ) * ∑ y, p y * geometricTrialsPMF (q y) d) (meanAttempts p q) ∧
    ((∀ y, 0 ≤ p y) → (∑ y, √(p y)) ^ 2 ≤ meanAttempts p q) ∧
    ((∀ y, 0 ≤ p y) → p ≠ 0 →
      (meanAttempts p q = (∑ y, √(p y)) ^ 2 ↔ ∀ y, q y = √(p y) / ∑ z, √(p z))) := by
  have hq1' : ∀ y, q y ≤ 1 := fun y => hq1 ▸ single_le_sum (fun z _ => (hq z).le) (mem_univ y)
  -- the weighted Cauchy–Schwarz inequality with its equality case, read with `a = √p`
  have hcs : (∀ y, 0 ≤ p y) → 0 < ∑ y, √(p y) → (∑ y, √(p y)) ^ 2 ≤ meanAttempts p q ∧
      (meanAttempts p q = (∑ y, √(p y)) ^ 2 ↔ ∀ y, q y = √(p y) / ∑ z, √(p z)) := by
    intro hp hS
    have habs : ∀ y, |√(p y)| = √(p y) := fun y => abs_of_nonneg (Real.sqrt_nonneg _)
    have hsq : ∀ y, √(p y) ^ 2 = p y := fun y => Real.sq_sqrt (hp y)
    have h := Finset.sq_sum_abs_le_sum_sq_div_and_eq_iff (fun y => √(p y)) q hq hq1.le
      (by simpa only [habs] using hS)
    simp only [habs, hsq] at h
    exact h
  refine ⟨?_, fun hp => ?_, fun hp hp0 => (hcs hp ?_).2⟩
  · have h : HasSum (fun d : ℕ => ∑ y, p y * ((d : ℝ) * geometricTrialsPMF (q y) d))
        (∑ y, p y * (1 / q y)) :=
      hasSum_sum fun y _ => (hasSum_mul_geometricTrialsPMF (hq y) (hq1' y)).mul_left (p y)
    convert h using 1
    · funext d
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    · exact sum_congr rfl fun y _ => by ring
  · rcases (sum_nonneg fun y _ => Real.sqrt_nonneg (p y)).eq_or_lt with h | h
    · rw [← h, sq, zero_mul]
      exact sum_nonneg fun y _ => div_nonneg (hp y) (hq y).le
    · exact (hcs hp h).1
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 hp0
    exact lt_of_lt_of_le (Real.sqrt_pos.2 (lt_of_le_of_ne (hp y) (Ne.symm hy)))
      (single_le_sum (f := fun y => √(p y)) (fun z _ => Real.sqrt_nonneg _) (mem_univ y))

/-! ### Temperature -/

-- For `a, b > 0`, `a^(1-β) b^β + b^(1-β) a^β = 2 √(ab) cosh((β - 1/2)(log b - log a))`.
private lemma pair_eq_cosh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    a ^ (1 - β) * b ^ β + b ^ (1 - β) * a ^ β =
      2 * (√(a * b) * Real.cosh ((β - 1 / 2) * (Real.log b - Real.log a))) := by
  have hs : √(a * b) = Real.exp ((Real.log a + Real.log b) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne']
    ring_nf
  rw [hs, Real.cosh_eq, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
  have e1 : Real.exp ((Real.log a + Real.log b) / 2) *
      Real.exp ((β - 1 / 2) * (Real.log b - Real.log a)) =
      Real.exp (Real.log a * (1 - β) + Real.log b * β) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp ((Real.log a + Real.log b) / 2) *
      Real.exp (-((β - 1 / 2) * (Real.log b - Real.log a))) =
      Real.exp (Real.log b * (1 - β) + Real.log a * β) := by
    rw [← Real.exp_add]
    ring_nf
  rw [← e1, ← e2]
  ring_nf

-- The mean number of attempts under `q_β` is `(∑ p^(1-β)) (∑ p^β)`.
private lemma meanAttempts_powerLaw {n : ℕ} {p : Fin n → ℝ} (hp : ∀ y, 0 < p y) (β : ℝ) :
    meanAttempts p (powerLaw p β) = (∑ y, p y ^ (1 - β)) * ∑ y, p y ^ β := by
  simp only [meanAttempts, powerLaw_apply, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have h1 : (0 : ℝ) < p y ^ β := Real.rpow_pos_of_pos (hp y) β
  rw [Real.rpow_sub (hp y), Real.rpow_one]
  field_simp

-- The same mean as a double sum of `√(p_y p_z) cosh((β - 1/2)(log p_z - log p_y))`.
private lemma meanAttempts_powerLaw_cosh {n : ℕ} {p : Fin n → ℝ} (hp : ∀ y, 0 < p y) (β : ℝ) :
    meanAttempts p (powerLaw p β) = ∑ y, ∑ z,
      √(p y * p z) * Real.cosh ((β - 1 / 2) * (Real.log (p z) - Real.log (p y))) := by
  rw [meanAttempts_powerLaw hp, sum_mul_sum]
  have hswap : ∑ y, ∑ z, p y ^ (1 - β) * p z ^ β = ∑ y, ∑ z, p z ^ (1 - β) * p y ^ β :=
    sum_comm
  have h2 : 2 * ∑ y, ∑ z, p y ^ (1 - β) * p z ^ β = 2 * ∑ y, ∑ z,
      √(p y * p z) * Real.cosh ((β - 1 / 2) * (Real.log (p z) - Real.log (p y))) := by
    rw [two_mul]
    nth_rewrite 2 [hswap]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ => pair_eq_cosh (hp y) (hp z) β
  linarith

/-- **For a belief $p > 0$ on $n$ answers and the law $q_\beta$ proportional to $p^\beta$, the mean
number of attempts $E(q_\beta) = \sum_y p(y)^{1-\beta} \sum_y p(y)^\beta$ depends only on
$|\beta - 1/2|$ and does not decrease with it, and $E(q_{1/2}) = (\sum_y \sqrt{p(y)})^2$; if $p$ is
a probability, then $E(q_1) = E(q_0) = n$ and $E(q_\beta) \ge n$ for $\beta \le 0$ and for
$\beta \ge 1$.** Let $p$ be a real function on a set of $n$ answers with $p(y) > 0$ for every $y$.
For a real number $\beta$ let $q_\beta(y) = p(y)^\beta / \sum_z p(z)^\beta$, and let
$E(q) = \sum_y p(y)/q(y)$. Then:

1. for every $\beta$, $q_\beta(y) > 0$ for every $y$, and $\sum_y q_\beta(y) = 1$ if $n \ge 1$;
2. $E(q_\beta) = \sum_y p(y)^{1-\beta} \cdot \sum_y p(y)^\beta$ for every $\beta$;
3. $E(q_{1-\beta}) = E(q_\beta)$ for every $\beta$;
4. $E(q_\beta) \le E(q_\gamma)$ whenever $|\beta - 1/2| \le |\gamma - 1/2|$;
5. $E(q_{1/2}) = (\sum_y \sqrt{p(y)})^2$;
6. if $\sum_y p(y) = 1$, then $q_1 = p$, $q_0(y) = 1/n$ for every $y$, $E(q_1) = E(q_0) = n$, and
   $E(q_\beta) \ge n$ whenever $\beta \le 0$ or $\beta \ge 1$.

Source: for a probability $p > 0$, item 5, that drawing from the law proportional to $\sqrt p$ takes
$(\sum_y \sqrt{p(y)})^2$ draws on average, and the values $E(q_1) = E(q_0) = n$ of item 6, that
drawing from the belief takes as many draws on average as drawing uniformly, are in W. H. Press,
*Strong profiling is not mathematically optimal for discovering rare malfeasors*, Proceedings of the
National Academy of Sciences 106, 2009 (not read; unverified). Derived here: the other items, with
their proofs. The mean number of guesses needed to find the right answer is the subject of J. L.
Massey, *Guessing and Entropy*, ISIT 1994 (not read; unverified) and E. Arikan, *An Inequality on
Guessing and its Application to Sequential Decoding*, IEEE Transactions on Information Theory 42,
1996 (not read; unverified). -/
theorem powerLaw_attempts {n : ℕ} {p : Fin n → ℝ} (hp : ∀ y, 0 < p y) :
    (∀ β, (∀ y, 0 < powerLaw p β y) ∧ (0 < n → ∑ y, powerLaw p β y = 1)) ∧
    (∀ β, meanAttempts p (powerLaw p β) = (∑ y, p y ^ (1 - β)) * ∑ y, p y ^ β) ∧
    (∀ β, meanAttempts p (powerLaw p (1 - β)) = meanAttempts p (powerLaw p β)) ∧
    (∀ β γ, |β - 1 / 2| ≤ |γ - 1 / 2| →
      meanAttempts p (powerLaw p β) ≤ meanAttempts p (powerLaw p γ)) ∧
    meanAttempts p (powerLaw p (1 / 2)) = (∑ y, √(p y)) ^ 2 ∧
    (∑ y, p y = 1 → powerLaw p 1 = p ∧ powerLaw p 0 = (fun _ => 1 / (n : ℝ)) ∧
      meanAttempts p (powerLaw p 1) = n ∧ meanAttempts p (powerLaw p 0) = n ∧
      ∀ β, (β ≤ 0 ∨ 1 ≤ β) → (n : ℝ) ≤ meanAttempts p (powerLaw p β)) := by
  have hmono : ∀ β γ, |β - 1 / 2| ≤ |γ - 1 / 2| →
      meanAttempts p (powerLaw p β) ≤ meanAttempts p (powerLaw p γ) := by
    intro β γ h
    rw [meanAttempts_powerLaw_cosh hp, meanAttempts_powerLaw_cosh hp]
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  refine ⟨fun β => ⟨fun y => ?_, fun hn => ?_⟩, meanAttempts_powerLaw hp, fun β => ?_, hmono,
    ?_, fun hp1 => ?_⟩
  · rw [powerLaw_apply]
    exact div_pos (Real.rpow_pos_of_pos (hp y) β)
      (sum_pos (fun z _ => Real.rpow_pos_of_pos (hp z) β) ⟨y, mem_univ _⟩)
  · exact sum_normalizeWeightsOrZero (sum_pos (fun z _ => Real.rpow_pos_of_pos (hp z) β)
      ⟨⟨0, hn⟩, mem_univ _⟩).ne'
  · rw [meanAttempts_powerLaw hp, meanAttempts_powerLaw hp, sub_sub_cancel, mul_comm]
  · rw [meanAttempts_powerLaw hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sq]
    simp only [Real.sqrt_eq_rpow]
  -- a law
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hp1
    · exact h
  have h1 : powerLaw p 1 = p := by
    funext y
    simp only [powerLaw_apply, Real.rpow_one, hp1, div_one]
  have h0 : powerLaw p 0 = fun _ => 1 / (n : ℝ) := by
    funext y
    simp [powerLaw_apply]
  have hE1 : meanAttempts p (powerLaw p 1) = n := by
    rw [h1]
    simp only [meanAttempts]
    rw [sum_congr rfl fun y _ => div_self (hp y).ne']
    simp
  refine ⟨h1, h0, hE1, ?_, fun β hβ => ?_⟩
  · rw [meanAttempts_powerLaw hp, sub_zero]
    simp [hp1]
  · rw [← hE1]
    refine hmono 1 β ?_
    rcases hβ with h | h
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2), abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2), abs_of_nonneg (by linarith)]
      linarith

/-! ### Trying each answer once -/

-- The lower bound `2 G - ∑ p ≤ (∑ √p)²` for a nonnegative antitone vector, by induction on `n`.
private lemma two_mul_sub_le_sq : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → Antitone p →
    2 * ∑ i : Fin n, ((i : ℝ) + 1) * p i - ∑ i, p i ≤ (∑ i, √(p i)) ^ 2
  | 0, p, _, _ => by simp
  | n + 1, p, hp, hanti => by
    have ih := two_mul_sub_le_sq n (fun i => p i.castSucc) (fun i => hp _)
      (fun i j hij => hanti (Fin.castSucc_le_castSucc_iff.2 hij))
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    -- every earlier answer is at least as likely as the last one
    have hlast : (n : ℝ) * p (Fin.last n) ≤ (∑ i : Fin n, √(p i.castSucc)) * √(p (Fin.last n)) := by
      rw [sum_mul]
      calc (n : ℝ) * p (Fin.last n) = ∑ _i : Fin n, √(p (Fin.last n)) * √(p (Fin.last n)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Real.mul_self_sqrt (hp _)]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (hanti (Fin.castSucc_lt_last i).le)) (Real.sqrt_nonneg _)
    have hsq : √(p (Fin.last n)) ^ 2 = p (Fin.last n) := Real.sq_sqrt (hp _)
    nlinarith

-- `∑_{i < n} (i + 1) = n (n + 1) / 2`.
private lemma sum_succ_cast (n : ℕ) : ∑ i : Fin n, ((i : ℝ) + 1) = n * (n + 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (n + 1))
  rw [sum_range_succ', Nat.add_sub_cancel] at h
  push_cast at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1) n]
  linarith

/-- **For a probability $p_1 \ge \dots \ge p_n$ on $n$ answers, trying each answer once in this
order takes $G = \sum_i i\,p_i$ attempts on average, no more than in any other order, and
$G \le 2G - 1 \le (\sum_i \sqrt{p_i})^2 \le H_n G$ with $H_n = \sum_{i=1}^n 1/i$; the middle
inequality is an equality for the uniform law, and the last one for $p_i$ proportional to
$1/i^2$.** Let $p_1, \dots, p_n$ be real numbers, let $G = \sum_{i=1}^n i\,p_i$ and let
$H_n = \sum_{i=1}^n 1/i$; when $p$ is a probability, $G$ is the mean number of attempts when the
$i$-th answer is tried at attempt $i$. Then:

1. if $p_1 \ge \dots \ge p_n$, then $G \le \sum_{i=1}^n i\,p_{\sigma(i)}$ for every permutation
   $\sigma$ of $\{1, \dots, n\}$;
2. if $p \ge 0$ and $\sum_i p_i = 1$, then $G \le 2G - 1$;
3. if $p \ge 0$, $p_1 \ge \dots \ge p_n$ and $\sum_i p_i = 1$, then
   $2G - 1 \le (\sum_i \sqrt{p_i})^2$;
4. if $p \ge 0$, then $(\sum_i \sqrt{p_i})^2 \le H_n G$;
5. if all $p_i$ are equal and $\sum_i p_i = 1$, then $(\sum_i \sqrt{p_i})^2 = 2G - 1$;
6. if $p \ge 0$ and $i^2 p_i$ is the same for all $i$, then $(\sum_i \sqrt{p_i})^2 = H_n G$.

Source: for probabilities, the optimal order in item 1 is in J. L. Massey, *Guessing and Entropy*,
ISIT 1994, p. 204 (not read; unverified), and in E. Arikan, *An Inequality on Guessing and its
Application to Sequential Decoding*, IEEE Transactions on Information Theory 42(1), 1996, Section
II-B, p. 101, by an exchange argument (not read; unverified). Item 3 is the first-moment bound of S.
Boztaş, *Comments on ‘An Inequality on Guessing and Its Application to Sequential Decoding’*, IEEE
Transactions on Information Theory 43(6), 1997, 2062–2063 (not read; unverified). Item 4 is the case
$a_i = i$, $\lambda = 1/2$ of Lemma 1, p. 100, of Arikan's paper, as in his second proof of his
inequality (1) there; his equation (5) keeps the sum $\sum_i 1/i$ before bounding it by $1 + \log n$
(not read; unverified). Derived here: item 2 and the equality cases of items 5 and 6, with their
proofs. -/
theorem memory_bounds {n : ℕ} {p : Fin n → ℝ} :
    (Antitone p → ∀ σ : Equiv.Perm (Fin n),
      ∑ k : Fin n, ((k : ℝ) + 1) * p k ≤ ∑ k : Fin n, ((k : ℝ) + 1) * p (σ k)) ∧
    ((∀ k, 0 ≤ p k) → ∑ k, p k = 1 →
      ∑ k : Fin n, ((k : ℝ) + 1) * p k ≤ 2 * ∑ k : Fin n, ((k : ℝ) + 1) * p k - 1) ∧
    ((∀ k, 0 ≤ p k) → Antitone p → ∑ k, p k = 1 →
      2 * ∑ k : Fin n, ((k : ℝ) + 1) * p k - 1 ≤ (∑ k, √(p k)) ^ 2) ∧
    ((∀ k, 0 ≤ p k) →
      (∑ k, √(p k)) ^ 2 ≤ (∑ k : Fin n, 1 / ((k : ℝ) + 1)) * ∑ k : Fin n, ((k : ℝ) + 1) * p k) ∧
    ((∀ k l, p k = p l) → ∑ k, p k = 1 →
      (∑ k, √(p k)) ^ 2 = 2 * ∑ k : Fin n, ((k : ℝ) + 1) * p k - 1) ∧
    ((∀ k, 0 ≤ p k) → (∀ k l : Fin n, ((k : ℝ) + 1) ^ 2 * p k = ((l : ℝ) + 1) ^ 2 * p l) →
      (∑ k, √(p k)) ^ 2 = (∑ k : Fin n, 1 / ((k : ℝ) + 1)) * ∑ k : Fin n, ((k : ℝ) + 1) * p k) := by
  have hpos : ∀ i : Fin n, (0 : ℝ) < (i : ℝ) + 1 := fun i => by positivity
  refine ⟨fun hanti σ => ?_, fun hp hp1 => ?_, fun hp hanti hp1 => ?_, fun hp => ?_,
    fun hc hp1 => ?_, fun hp hc => ?_⟩
  · -- the rearrangement inequality
    have hmono : Monotone fun i : Fin n => (i : ℝ) + 1 := fun i j hij => by
      have h : (i : ℕ) ≤ j := hij
      have h' : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_le.2 h
      change ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) + 1
      linarith
    exact (hmono.antivary hanti).sum_mul_le_sum_mul_comp_perm
  · have : 1 ≤ ∑ i : Fin n, ((i : ℝ) + 1) * p i := by
      calc (1 : ℝ) = ∑ i, p i := hp1.symm
        _ ≤ _ := sum_le_sum fun i _ => le_mul_of_one_le_left (hp i)
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  · have := two_mul_sub_le_sq n p hp hanti
    rwa [hp1] at this
  · -- Cauchy–Schwarz with `√((i + 1) p_i)` and `1 / √(i + 1)`
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n => √(((i : ℝ) + 1) * p i))
      (fun i => 1 / √((i : ℝ) + 1))
    have e1 : ∀ i : Fin n, √(((i : ℝ) + 1) * p i) * (1 / √((i : ℝ) + 1)) = √(p i) := fun i => by
      rw [Real.sqrt_mul (hpos i).le]
      field_simp
    have e2 : ∀ i : Fin n, √(((i : ℝ) + 1) * p i) ^ 2 = ((i : ℝ) + 1) * p i := fun i =>
      Real.sq_sqrt (mul_nonneg (hpos i).le (hp i))
    have e3 : ∀ i : Fin n, (1 / √((i : ℝ) + 1)) ^ 2 = 1 / ((i : ℝ) + 1) := fun i => by
      rw [div_pow, Real.sq_sqrt (hpos i).le, one_pow]
    simp only [e1, e2, e3] at h
    linarith
  · -- the uniform law
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hp1
      · exact h
    have hu : ∀ i, p i = 1 / n := fun i => by
      have : ∑ j, p j = n * p i := by
        rw [sum_congr rfl fun j _ => hc j i, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hp1] at this
      have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      linarith
    simp only [hu]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, sum_succ_cast]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · -- `p_i (i + 1)²` constant
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    set c := p ⟨0, h⟩ with hcdef
    have hc0 : 0 ≤ c := hp _
    have hpc : ∀ i : Fin n, p i = c / ((i : ℝ) + 1) ^ 2 := fun i => by
      have := hc i ⟨0, h⟩
      simp only [Nat.cast_zero, zero_add, one_pow, one_mul] at this
      rw [← hcdef] at this
      field_simp
      linarith
    have hs : ∀ i : Fin n, √(p i) = √c * (1 / ((i : ℝ) + 1)) := fun i => by
      rw [hpc i, Real.sqrt_div hc0, Real.sqrt_sq (hpos i).le]
      ring
    have hg : ∀ i : Fin n, ((i : ℝ) + 1) * p i = c * (1 / ((i : ℝ) + 1)) := fun i => by
      rw [hpc i]
      field_simp
    simp only [hs, hg, ← mul_sum]
    rw [mul_pow, Real.sq_sqrt hc0]
    ring

end Cslib.MachineLearning.AttemptsUntilRight
