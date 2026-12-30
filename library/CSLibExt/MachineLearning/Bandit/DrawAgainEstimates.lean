/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Regret
public import Mathlib.Analysis.SpecialFunctions.Exp
import CSLibExt.MachineLearning.Hedge
import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
import MathlibExt.Probability.FiniteProbability

/-!
# Draw-again estimates for bandits

Learning from bandit feedback usually divides the loss of the arm played by the probability of
playing it. When the policy can only be sampled, that probability is not available. Draw again from
the same law, count the draws until the arm played comes back, and multiply the loss by that count:
how good is this estimate, and what does it cost?

**Setting.** There are $k$ arms and a law $q$ on them. An arm $I$ is drawn from $q$, then $M$
independent redraws $x_1, \dots, x_M$ from $q$; $K$ is the first $j$ with $x_j = I$, capped at $M$.
For losses $\ell$ the estimate is $\hat\ell(i) = \ell_i K$ when $I = i$ and $0$ otherwise: it uses
only the loss of the arm played and the redraws, not the probabilities. The policy studied here
plays exponential weights $P_t(i) \propto e^{-\eta \hat S_t(i)}$ of the sums $\hat S_t$ of the
estimates of the earlier rounds, against losses $\ell_t(i)$ fixed in advance.

* `drawCount`, `roundMass`, `drawEstimate`: the number of redraws until an arm comes back, capped at
  $M$; the mass $q_I \prod_j q_{x_j}$ of an arm and its redraws; the draw-again estimate.
* `drawCount_spec`: for a probability vector $q$, the masses form a probability law; for $q_i > 0$,
  $q_i \mathbb{E}[K \mid I = i] = 1 - (1 - q_i)^M$ and $q_i^2 \mathbb{E}[K^2 \mid I = i] \le 2 -
  q_i$; and $\mathbb{E}[\hat\ell(i)] = \ell_i (1 - (1 - q_i)^M)$ and $q_i
  \mathbb{E}[\hat\ell(i)^2] \le (2 - q_i) \ell_i^2$.
* `draw_price`: for a probability vector $q$, the bias $\sum_i q_i (\ell_i -
  \mathbb{E}[\hat\ell(i)])$ is at most $k/(eM)$ for $M \ge 1$ and losses at most $1$, and
  $\mathbb{E}[K] = \sum_i (1 - (1 - q_i)^M)$ is at most $k$ and at most $M$.
* `cumDrawEstimate`, `runMass`, `drawAgainRegret`: the sums of the estimates along a history, the
  law of a run of $n$ rounds of exponential weights with draw-again estimates, and its expected
  regret.
* `runMass_spec`: for $k \ge 1$ the run masses are nonnegative and sum to $1$.
* `drawAgainRegret_le`: for $k \ge 1$, $M \ge 1$, $\eta > 0$ and losses in $[0, 1]$, the expected
  regret is at most $\log k/\eta + \eta k n + k n/(eM)$.
* `drawAgainRegret_tuned`: for $k \ge 1$, losses in $[0, 1]$, $\eta = \sqrt{\log k/(k n)}$ and $M
  \ge \max(1, \sqrt{k n/\log k})$, the expected regret is at most $(2 + 1/e) \sqrt{k n \log k}$.

**Reading.** Whatever the probabilities are, the number $K$ of redraws needed until the arm played
comes back, capped at $M$, is on average at most $k$ and at most $M$. For nonnegative losses the
mean estimate is at most the loss; for losses in $[0, 1]$ the bias of the mean loss of a round is at
most $k/(eM)$, and for $q_i > 0$ the second moment of the estimate of arm $i$ is at most $(2 - q_i)
\ell_i^2/q_i$. Here the policy is exponential weights, whose probabilities are known; the estimate
does not use them. For $k \ge 1$, losses in $[0, 1]$ fixed in advance, $\eta = \sqrt{\log k/(k n)}$
and $M \ge \max(1, \sqrt{k n/\log k})$ the regret is at most $(2 + 1/e) \sqrt{k n \log k}$.

Not claimed: lower bounds, a perturbed leader, adversaries that react to the play, or losses outside
$[0, 1]$ in the regret bounds.

## References

* G. Neu and G. Bartók, *An efficient algorithm for learning with semi-bandit feedback*, Algorithmic
  Learning Theory (ALT 2013), Springer, 2013.
* G. Neu and G. Bartók, *Importance weighting without importance weights: an efficient algorithm for
  combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Sections
  11.1 and 11.2, Eq. (11.14) and the proof of Theorem 11.2.
-/

@[expose] public section

open Finset Cslib.MachineLearning.Hedge Cslib.MachineLearning.Bandit.Adversarial
open MathlibExt.Probability.FiniteProbability (sum_pi_prod_eq_one)

namespace Cslib.MachineLearning.Bandit.Adversarial.DrawAgain

variable {k : ℕ}

/-- **Number of redraws until an arm comes back, capped at $M$.** For $k$ arms, an arm $i$, a cap
$M$ and redraws $x_1, \dots, x_M$ of arms, the count is $K = \min(M, j)$ for the first $j$ with $x_j
= i$, and $K = M$ when no redraw is $i$; for $M = 0$ it is $0$. The count reads only the first $M -
1$ redraws: when they all differ from $i$, the count is $M$ whatever the last redraw is.

Source: the count of geometric resampling: G. Neu and G. Bartók, *An efficient algorithm for
learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013), Springer, 2013; G. Neu
and G. Bartók, *Importance weighting without importance weights: an efficient algorithm for
combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016). -/
def drawCount (i : Fin k) : (M : ℕ) → (Fin M → Fin k) → ℕ
  | 0, _ => 0
  | M + 1, x => if x 0 = i then 1 else drawCount i M (Fin.tail x) + 1

/-- **Mass of an arm and $M$ independent redraws.** For $k$ arms, weights $q_1, \dots, q_k$ and an
outcome $(i, x_1, \dots, x_M)$ of an arm and $M$ redraws, the mass is $q_i \prod_{j=1}^M q_{x_j}$.
For a probability vector $q$ this is the law of an arm drawn from $q$ followed by $M$ independent
redraws from $q$.

Source: the redraws of geometric resampling: G. Neu and G. Bartók, *An efficient algorithm for
learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013), Springer, 2013; G. Neu
and G. Bartók, *Importance weighting without importance weights: an efficient algorithm for
combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016). -/
noncomputable def roundMass {M : ℕ} (q : Fin k → ℝ) (ω : Fin k × (Fin M → Fin k)) : ℝ :=
  q ω.1 * ∏ j, q (ω.2 j)

/-- **Draw-again estimate of a loss vector.** For $k$ arms, losses $\ell_1, \dots, \ell_k$, an
outcome $(I, x_1, \dots, x_M)$ of the arm played and $M$ redraws, and an arm $i$, the estimate is
$\hat\ell(i) = \ell_i K$ when $I = i$, where $K$ is the number of redraws until $i$ comes back,
capped at $M$, and $\hat\ell(i) = 0$ otherwise. It uses only the loss $\ell_I$ of the arm played,
and no probability.

Source: the geometric resampling estimate: G. Neu and G. Bartók, *An efficient algorithm for
learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013), Springer, 2013; G. Neu
and G. Bartók, *Importance weighting without importance weights: an efficient algorithm for
combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016). -/
noncomputable def drawEstimate {M : ℕ} (ℓ : Fin k → ℝ) (ω : Fin k × (Fin M → Fin k))
    (i : Fin k) : ℝ :=
  if ω.1 = i then ℓ i * drawCount i M ω.2 else 0

/-! ### Sums over the redraws -/

-- One more redraw: the first redraw either returns the arm or not.
private theorem sum_drawCount_succ {q : Fin k → ℝ} (hsum : ∑ i, q i = 1) (i : Fin k) (M : ℕ)
    (f : ℕ → ℝ) :
    ∑ x : Fin (M + 1) → Fin k, (∏ j, q (x j)) * f (drawCount i (M + 1) x) =
      q i * f 1 + (1 - q i) * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * f (drawCount i M x + 1) := by
  rw [← (Fin.consEquiv fun _ ↦ Fin k).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, drawCount,
    Fin.tail_cons]
  have h : ∀ a : Fin k, ∑ x : Fin M → Fin k, q a * (∏ j, q (x j)) *
      f (if a = i then 1 else drawCount i M x + 1) =
      if a = i then q a * f 1 else
        q a * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * f (drawCount i M x + 1) := by
    intro a
    split_ifs with ha
    · rw [← sum_mul, ← mul_sum, sum_pi_prod_eq_one hsum, mul_one]
    · rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
  rw [sum_congr rfl fun a _ ↦ h a, sum_ite]
  simp only [← sum_mul]
  have h1 : ∑ a ∈ univ.filter (fun a ↦ a = i), q a = q i := by
    rw [filter_eq' univ i]
    simp
  have h2 : ∑ a ∈ univ.filter (fun a ↦ ¬ a = i), q a = 1 - q i := by
    rw [← hsum, ← sum_filter_add_sum_filter_not univ (fun a ↦ a = i), h1]
    ring
  rw [h1, h2]

-- The weights `q` are at most `1`.
private theorem le_one_of_sum {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (i : Fin k) : q i ≤ 1 :=
  hsum ▸ single_le_sum (fun j _ ↦ hq j) (mem_univ i)

-- The mean count: `q_i` times the mean of `K` is `1 - (1 - q_i)^M`.
private theorem mul_sum_drawCount {q : Fin k → ℝ} (hsum : ∑ i, q i = 1) (i : Fin k) :
    ∀ M : ℕ, q i * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) =
      1 - (1 - q i) ^ M
  | 0 => by simp [drawCount]
  | M + 1 => by
    have h := sum_drawCount_succ hsum i M (fun m ↦ (m : ℝ))
    simp only [Nat.cast_add, Nat.cast_one, mul_add, sum_add_distrib, mul_one,
      sum_pi_prod_eq_one hsum] at h
    rw [h]
    have ih := mul_sum_drawCount hsum i M
    calc q i * (q i + ((1 - q i) * ∑ x : Fin M → Fin k, (∏ j, q (x j)) *
          (drawCount i M x : ℝ) + (1 - q i)))
        = q i * q i + (1 - q i) * (q i * ∑ x : Fin M → Fin k, (∏ j, q (x j)) *
          (drawCount i M x : ℝ)) + q i * (1 - q i) := by ring
      _ = 1 - (1 - q i) ^ (M + 1) := by rw [ih, pow_succ]; ring

-- The second moment of the count.
private theorem sq_mul_sum_drawCount_sq_le {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i = 1) (i : Fin k) :
    ∀ M : ℕ, q i ^ 2 * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) ^ 2 ≤
      2 - q i
  | 0 => by
    have := le_one_of_sum hq hsum i
    simp [drawCount]
    linarith
  | M + 1 => by
    have h := sum_drawCount_succ hsum i M (fun m ↦ (m : ℝ) ^ 2)
    have e : ∀ x : Fin M → Fin k, (∏ j, q (x j)) * ((drawCount i M x + 1 : ℕ) : ℝ) ^ 2 =
        (∏ j, q (x j)) * (drawCount i M x : ℝ) ^ 2 +
          2 * ((∏ j, q (x j)) * (drawCount i M x : ℝ)) + ∏ j, q (x j) := by
      intro x
      push_cast
      ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_pi_prod_eq_one hsum] at h
    rw [h]
    have ih := sq_mul_sum_drawCount_sq_le hq hsum i M
    have hm := mul_sum_drawCount hsum i M
    have h1 := le_one_of_sum hq hsum i
    have h0 := hq i
    have hp : 0 ≤ (1 - q i) ^ M := pow_nonneg (by linarith) M
    set s := ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) ^ 2
    set m := ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ)
    have hqm : q i * m ≤ 1 := by rw [hm]; linarith
    have h2 : q i ^ 2 * (q i * ((1 : ℕ) : ℝ) ^ 2 + (1 - q i) * (s + 2 * m + 1)) =
        q i ^ 3 + (1 - q i) * (q i ^ 2 * s + 2 * q i * (q i * m) + q i ^ 2) := by
      push_cast
      ring
    rw [h2]
    have h3 : q i ^ 2 * s + 2 * q i * (q i * m) + q i ^ 2 ≤ 2 - q i + 2 * q i + q i ^ 2 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - q i)]

-- Sums over the outcomes of a round split into the arm and the redraws.
private theorem sum_roundMass {M : ℕ} (q : Fin k → ℝ) (F : Fin k → (Fin M → Fin k) → ℝ) :
    ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω * F ω.1 ω.2 =
      ∑ a, q a * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * F a x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ ↦ by simp only [roundMass]; ring

/-- **For a probability vector $q$ on $k$ arms, an arm $i$, a cap $M$ and losses $\ell$, the law of
an arm and $M$ redraws is a probability law, $q_i$ times the mean count of the redraws until $i$
comes back is $1 - (1 - q_i)^M$, $q_i^2$ times its mean square is at most $2 - q_i$, the mean of the
draw-again estimate of arm $i$ is $\ell_i (1 - (1 - q_i)^M)$, and $q_i$ times its mean square is at
most $(2 - q_i) \ell_i^2$.**

Let $q_1, \dots, q_k \ge 0$ with $\sum_j q_j = 1$, let $M \ge 0$, let $i$ be an arm and $\ell_1,
\dots, \ell_k$ real losses. Let $I$ be drawn from $q$ and $x_1, \dots, x_M$ be independent redraws
from $q$, let $K_i$ be the number of redraws until $i$ comes back, capped at $M$, and let
$\hat\ell(i) = \ell_i K_i$ when $I = i$ and $0$ otherwise. Since the redraws do not depend on $I$,
for $q_i > 0$ the law of $K_i$ given $I = i$ is the law of $K_i$.

1. The masses $q_I \prod_j q_{x_j}$ are nonnegative and sum to $1$.
2. $q_i \, \mathbb{E}[K_i] = 1 - (1 - q_i)^M$.
3. If $q_i > 0$, then $\mathbb{E}[K_i] = (1 - (1 - q_i)^M)/q_i$.
4. $q_i^2 \, \mathbb{E}[K_i^2] \le 2 - q_i$.
5. $\mathbb{E}[\hat\ell(i)] = \ell_i (1 - (1 - q_i)^M)$.
6. $q_i \, \mathbb{E}[\hat\ell(i)^2] \le (2 - q_i) \ell_i^2$, that is, for $q_i > 0$,
   $\mathbb{E}[\hat\ell(i)^2] \le (2 - q_i) \ell_i^2 / q_i$.

Source: the moments of the count and of the estimate in the analysis of geometric resampling, items
2, 3 and 5, and in substance the bounds on the mean squares, items 4 and 6: G. Neu and G. Bartók,
*An efficient algorithm for learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT
2013), Springer, 2013; G. Neu and G. Bartók, *Importance weighting without importance weights: an
efficient algorithm for combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016).
Derived here: item 1, the constant $2 - q_i$, and the forms without division, which allow $q_i = 0$,
with their proofs. -/
theorem drawCount_spec {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (M : ℕ)
    (i : Fin k) (ℓ : Fin k → ℝ) :
    ((∀ ω : Fin k × (Fin M → Fin k), 0 ≤ roundMass q ω) ∧
      ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω = 1) ∧
    q i * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) = 1 - (1 - q i) ^ M ∧
    (0 < q i → ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) =
      (1 - (1 - q i) ^ M) / q i) ∧
    q i ^ 2 * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) ^ 2 ≤ 2 - q i ∧
    ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω * drawEstimate ℓ ω i =
      ℓ i * (1 - (1 - q i) ^ M) ∧
    q i * ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω * drawEstimate ℓ ω i ^ 2 ≤
      (2 - q i) * ℓ i ^ 2 := by
  have hm := mul_sum_drawCount hsum i M
  have hs := sq_mul_sum_drawCount_sq_le hq hsum i M
  refine ⟨⟨fun ω ↦ mul_nonneg (hq _) (prod_nonneg fun j _ ↦ hq _), ?_⟩, hm, fun hpos ↦ ?_, hs,
    ?_, ?_⟩
  · have := sum_roundMass (M := M) q (fun _ _ ↦ 1)
    simp only [mul_one, sum_pi_prod_eq_one hsum, hsum] at this
    exact this
  · rw [eq_div_iff hpos.ne', mul_comm, hm]
  · have := sum_roundMass q (fun a x ↦ if a = i then ℓ i * drawCount i M x else 0)
    simp only [drawEstimate] at this ⊢
    rw [this, sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp only [↓reduceIte]
    simp only [mul_left_comm _ (ℓ i), ← mul_sum]
    linear_combination (ℓ i) * hm
  · have := sum_roundMass q (fun a x ↦ (if a = i then ℓ i * drawCount i M x else 0) ^ 2)
    simp only [drawEstimate] at this ⊢
    rw [this, sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp only [↓reduceIte]
    have e : ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (ℓ i * (drawCount i M x : ℝ)) ^ 2 =
        ℓ i ^ 2 * ∑ x : Fin M → Fin k, (∏ j, q (x j)) * (drawCount i M x : ℝ) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (ℓ i))]

-- For `0 ≤ q ≤ 1` and `M ≥ 1`, `q (1 - q)^M ≤ 1/(e M)`.
private theorem mul_compl_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    q * (1 - q) ^ M ≤ 1 / (Real.exp 1 * M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (1 - q) ^ M ≤ Real.exp (-(q * M)) := by
    calc (1 - q) ^ M ≤ Real.exp (-q) ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) M
      _ = Real.exp (-(q * M)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : q * M * Real.exp (-(q * M)) ≤ Real.exp (-1) := by
    by_cases h : q * M = 1
    · rw [h]
      simp
    · exact (Real.mul_exp_neg_lt_exp_neg_one h).le
  rw [Real.exp_neg 1, ← one_div] at h3
  rw [div_mul_eq_div_div, le_div_iff₀ hM']
  calc q * (1 - q) ^ M * M ≤ q * Real.exp (-(q * M)) * M := by
        gcongr
    _ = q * M * Real.exp (-(q * M)) := by ring
    _ ≤ 1 / Real.exp 1 := h3

/-- **For a probability vector $q$ on $k$ arms and a cap $M$, the bias of the draw-again estimates
is at most $k/(eM)$ for $M \ge 1$ and losses at most $1$, and the mean number of redraws until the
played arm comes back is $\sum_i (1 - (1 - q_i)^M)$, at most $k$ and at most $M$.**

Let $q_1, \dots, q_k \ge 0$ with $\sum_j q_j = 1$ and $M \ge 0$. Let $I$ be drawn from $q$ and $x_1,
\dots, x_M$ be independent redraws from $q$, let $K$ be the number of redraws until $I$ comes back,
capped at $M$, and for losses $\ell$ let $\hat\ell(i) = \ell_i K$ when $I = i$ and $0$ otherwise.

1. If $M \ge 1$ and $\ell_i \le 1$ for every $i$, then $\sum_i q_i (\ell_i -
   \mathbb{E}[\hat\ell(i)]) \le k/(eM)$.
2. $\mathbb{E}[K] = \sum_i (1 - (1 - q_i)^M)$.
3. $\sum_i (1 - (1 - q_i)^M) \le k$.
4. $\sum_i (1 - (1 - q_i)^M) \le M$.

Source: item 1 is the bias bound of geometric resampling, and item 3 is, in substance, the remark
that the redraws needed are on average at most the number of arms: G. Neu and G. Bartók, *An
efficient algorithm for learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013),
Springer, 2013; G. Neu and G. Bartók, *Importance weighting without importance weights: an efficient
algorithm for combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016). Derived
here: items 2 and 4, with their proofs. -/
theorem draw_price {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (M : ℕ) :
    (1 ≤ M → ∀ ℓ : Fin k → ℝ, (∀ i, ℓ i ≤ 1) →
      ∑ i, q i * (ℓ i - ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω * drawEstimate ℓ ω i) ≤
        k / (Real.exp 1 * M)) ∧
    ∑ ω : Fin k × (Fin M → Fin k), roundMass q ω * (drawCount ω.1 M ω.2 : ℝ) =
      ∑ i, (1 - (1 - q i) ^ M) ∧
    ∑ i, (1 - (1 - q i) ^ M) ≤ k ∧ ∑ i, (1 - (1 - q i) ^ M) ≤ M := by
  have hle := le_one_of_sum hq hsum
  refine ⟨fun hM ℓ hℓ ↦ ?_, ?_, ?_, ?_⟩
  · have e : ∀ i, q i * (ℓ i - ∑ ω : Fin k × (Fin M → Fin k),
        roundMass q ω * drawEstimate ℓ ω i) = ℓ i * (q i * (1 - q i) ^ M) := fun i ↦ by
      rw [(drawCount_spec hq hsum M i ℓ).2.2.2.2.1]
      ring
    simp only [e]
    calc ∑ i, ℓ i * (q i * (1 - q i) ^ M) ≤ ∑ _i : Fin k, 1 / (Real.exp 1 * M) :=
          sum_le_sum fun i _ ↦ by
            have h0 : 0 ≤ q i * (1 - q i) ^ M :=
              mul_nonneg (hq i) (pow_nonneg (by linarith [hle i]) M)
            calc ℓ i * (q i * (1 - q i) ^ M) ≤ 1 * (q i * (1 - q i) ^ M) :=
                  mul_le_mul_of_nonneg_right (hℓ i) h0
              _ ≤ 1 / (Real.exp 1 * M) := by
                  rw [one_mul]; exact mul_compl_pow_le (hq i) (hle i) hM
      _ = k / (Real.exp 1 * M) := by simp [div_eq_mul_inv]
  · rw [sum_roundMass q (fun a x ↦ (drawCount a M x : ℝ))]
    exact sum_congr rfl fun i _ ↦ (drawCount_spec hq hsum M i 0).2.1
  · calc ∑ i, (1 - (1 - q i) ^ M) ≤ ∑ _i : Fin k, (1 : ℝ) :=
          sum_le_sum fun i _ ↦ by linarith [pow_nonneg (by linarith [hle i] : 0 ≤ 1 - q i) M]
      _ = k := by simp
  · calc ∑ i, (1 - (1 - q i) ^ M) ≤ ∑ i, (M : ℝ) * q i :=
          sum_le_sum fun i _ ↦ by
            have := one_add_mul_le_pow (by linarith [hle i] : (-2 : ℝ) ≤ -q i) M
            have e : (1 + -q i) = 1 - q i := by ring
            rw [e] at this
            nlinarith
      _ = M := by rw [← mul_sum, hsum, mul_one]

/-! ### The run -/

/-- **Cumulative draw-again estimates along a history.** For $k$ arms, losses $\ell_t(i)$ of the
arms in the rounds $t = 0, 1, \dots$, and a history of $t$ rounds, each an outcome of the arm played
and its $M$ redraws, the cumulative estimate of arm $i$ is the sum over the rounds $s < t$ of the
draw-again estimate of $\ell_s$ at arm $i$ from the outcome of round $s$; it is $0$ for $t = 0$.

Source: the sums of the estimates of geometric resampling: G. Neu and G. Bartók, *An efficient
algorithm for learning with semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013), Springer,
2013; G. Neu and G. Bartók, *Importance weighting without importance weights: an efficient algorithm
for combinatorial semi-bandits*, Journal of Machine Learning Research 17 (2016). -/
noncomputable def cumDrawEstimate {M : ℕ} (ℓ : ℕ → Fin k → ℝ) :
    (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun i ↦
      cumDrawEstimate ℓ t (Fin.init h) i + drawEstimate (ℓ t) (h (Fin.last t)) i

/-- **Mass of a run of exponential weights with draw-again estimates.** For $k$ arms, a learning
rate $\eta$, losses $\ell_t(i)$ fixed in advance and a history $h$ of $n$ rounds, each an outcome
$(I_t, x_{t,1}, \dots, x_{t,M})$ of the arm played and its $M$ redraws, the mass of $h$ is

$$\prod_{t < n} P_t(I_t) \prod_{j=1}^M P_t(x_{t,j}), \qquad
  P_t(i) = \frac{e^{-\eta \hat S_t(i)}}{\sum_{j=1}^k e^{-\eta \hat S_t(j)}},$$

where $\hat S_t$ is the cumulative draw-again estimate of the first $t$ rounds of $h$; for $n = 0$
it is $1$. In round $t$ the arm and its redraws are drawn independently from the exponential weights
$P_t$ of the estimates of the earlier rounds.

Source: exponential weights with draw-again estimates: introduced here. -/
noncomputable def runMass {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) :
    (n : ℕ) → (Fin n → Fin k × (Fin M → Fin k)) → ℝ
  | 0, _ => 1
  | n + 1, h => runMass η ℓ n (Fin.init h) *
      roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n (Fin.init h))) (h (Fin.last n))

/-- **Regret of exponential weights with draw-again estimates.** For $k \ge 1$ arms, a cap $M$, a
learning rate $\eta$, losses $\ell_t(i)$ fixed in advance and a horizon $n$, the regret is
$\mathbb{E} \sum_{t < n} \ell_t(I_t) - \min_i \sum_{t < n} \ell_t(i)$, where $I_t$ is the arm played
in round $t$ under the law of the run of exponential weights with draw-again estimates.

Source: the regret in loss form of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Sections 11.1 and 11.2, for this policy. -/
noncomputable def drawAgainRegret [NeZero k] (M : ℕ) (η : ℝ) (ℓ : ℕ → Fin k → ℝ) (n : ℕ) : ℝ :=
  ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * ∑ t : Fin n, ℓ t (h t).1 -
    univ.inf' univ_nonempty fun i ↦ ∑ t ∈ range n, ℓ t i

-- Sums over the histories of `n + 1` rounds, split at the last round.
private theorem sum_runMass_succ {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) (n : ℕ)
    (F : (Fin (n + 1) → Fin k × (Fin M → Fin k)) → ℝ) :
    ∑ h, runMass η ℓ (n + 1) h * F h =
      ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
        ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω * F (Fin.snoc h ω) := by
  rw [← (Fin.snocEquiv fun _ ↦ Fin k × (Fin M → Fin k)).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  simp only [Fin.snocEquiv_apply, runMass, Fin.init_snoc, Fin.snoc_last]
  ring

/-- **For $k \ge 1$ arms, every cap $M$, learning rate $\eta$, losses fixed in advance and horizon
$n$, the masses of the runs of exponential weights with draw-again estimates are nonnegative and sum
to $1$.**

Let $k \ge 1$, $M \ge 0$, $\eta$ real, $\ell_t(i)$ real losses and $n \ge 0$. The masses of the
histories of $n$ rounds, each an arm and $M$ redraws drawn from the exponential weights of the
draw-again estimates of the earlier rounds, are nonnegative and sum to $1$: they are a probability
law.

Source: derived here. -/
theorem runMass_spec [NeZero k] (M : ℕ) (η : ℝ) (ℓ : ℕ → Fin k → ℝ) :
    ∀ n : ℕ, (∀ h : Fin n → Fin k × (Fin M → Fin k), 0 ≤ runMass η ℓ n h) ∧
      ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h = 1
  | 0 => ⟨fun _ ↦ zero_le_one, by simp [runMass]⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := runMass_spec M η ℓ n
    refine ⟨fun h ↦ mul_nonneg (h0 _) ((drawCount_spec (fun j ↦ (exp3HedgeProb_pos η _ j).le)
      (sum_exp3HedgeProb η _) M 0 0).1.1 _), ?_⟩
    have := sum_runMass_succ η ℓ n (M := M) fun _ ↦ 1
    simp only [mul_one] at this
    rw [this]
    simp only [(drawCount_spec (fun j ↦ (exp3HedgeProb_pos η _ j).le) (sum_exp3HedgeProb η _) M
      0 0).1.2, mul_one, h1]

/-! ### Sums over the rounds -/

-- The sum over the rounds of a history of a term that depends on the earlier rounds and on the
-- outcome of the current round.
private noncomputable def roundSum {M : ℕ}
    (G : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ) :
    (n : ℕ) → (Fin n → Fin k × (Fin M → Fin k)) → ℝ
  | 0, _ => 0
  | n + 1, h => roundSum G n (Fin.init h) + G n (Fin.init h) (h (Fin.last n))

-- Comparison of the expected sums of two terms over the rounds, when in every round the means of
-- the two terms differ by at most `φ t`.
private theorem sum_roundSum_le [NeZero k] {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ)
    (G G' : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ)
    (φ : ℕ → ℝ) : ∀ n : ℕ, (∀ t < n, ∀ h : Fin t → Fin k × (Fin M → Fin k),
      ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ t h)) ω * G t h ω ≤
        ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ t h)) ω * G' t h ω + φ t) →
    ∑ h, runMass η ℓ n h * roundSum G n h ≤
      ∑ h, runMass η ℓ n h * roundSum G' n h + ∑ t ∈ range n, φ t
  | 0, _ => by simp [roundSum]
  | n + 1, hG => by
    have ih := sum_roundSum_le η ℓ G G' φ n fun t ht ↦ hG t (by omega)
    have hm : ∀ h : Fin n → Fin k × (Fin M → Fin k),
        ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω = 1 := fun h ↦
      (drawCount_spec (fun j ↦ (exp3HedgeProb_pos η _ j).le) (sum_exp3HedgeProb η _) M 0 0).1.2
    have step : ∀ (H : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) →
        Fin k × (Fin M → Fin k) → ℝ),
        ∑ h, runMass η ℓ (n + 1) h * roundSum H (n + 1) h =
          ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * roundSum H n h +
            ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
              ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω * H n h ω := by
      intro H
      rw [sum_runMass_succ, ← sum_add_distrib]
      refine sum_congr rfl fun h _ ↦ ?_
      simp only [roundSum, Fin.init_snoc, Fin.snoc_last, mul_add, sum_add_distrib, ← sum_mul,
        hm h, one_mul]
    rw [step, step, sum_range_succ]
    have h2 : ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
        ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω * G n h ω ≤
          ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
            ∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω * G' n h ω + φ n := by
      calc _ ≤ ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
            (∑ ω, roundMass (exp3HedgeProb η (cumDrawEstimate ℓ n h)) ω * G' n h ω + φ n) :=
            sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hG n (by omega) h)
              ((runMass_spec M η ℓ n).1 h)
        _ = _ := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, (runMass_spec M η ℓ n).2, one_mul]
    linarith

-- The sum of the zero term.
private theorem roundSum_zero {M : ℕ} : ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
    roundSum (fun _ _ _ ↦ 0) n h = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [roundSum, roundSum_zero n, add_zero]

/-! ### The link with Hedge -/

-- The estimates of the rounds of a history, as a list of loss vectors for Hedge.
private noncomputable def estList {M : ℕ} (ℓ : ℕ → Fin k → ℝ) :
    (n : ℕ) → (Fin n → Fin k × (Fin M → Fin k)) → List (Fin k → ℝ)
  | 0, _ => []
  | n + 1, h => estList ℓ n (Fin.init h) ++ [drawEstimate (ℓ n) (h (Fin.last n))]

-- The total estimated loss of an arm along a history is its cumulative estimate.
private theorem expertLoss_estList {M : ℕ} (ℓ : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
      expertLoss i (estList ℓ n h) = cumDrawEstimate ℓ n h i
  | 0, _ => by simp [estList, expertLoss, cumDrawEstimate]
  | n + 1, h => by
    rw [estList, cumDrawEstimate]
    simp only [← expertLoss_estList ℓ i n (Fin.init h)]
    simp [expertLoss]

-- The Hedge weights from unit weights along a history.
private theorem weights_estList {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) (n : ℕ)
    (h : Fin n → Fin k × (Fin M → Fin k)) :
    weights η (estList ℓ n h) (fun _ ↦ 1) = fun i ↦ Real.exp (-η * cumDrawEstimate ℓ n h i) := by
  funext i
  rw [weights_apply, one_mul, expertLoss_estList]

-- The loss of a Hedge round at the exponential weights is the mean under the probabilities.
private theorem roundLoss_estList {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) (n : ℕ)
    (h : Fin n → Fin k × (Fin M → Fin k)) (v : Fin k → ℝ) (e : ℕ) :
    (∑ i, weights η (estList ℓ n h) (fun _ ↦ 1) i * v i ^ e) /
        total (weights η (estList ℓ n h) (fun _ ↦ 1)) =
      ∑ i, exp3HedgeProb η (cumDrawEstimate ℓ n h) i * v i ^ e := by
  rw [weights_estList, total, sum_div]
  exact sum_congr rfl fun i _ ↦ by rw [exp3HedgeProb]; ring

-- The loss of Hedge along a history is the sum over the rounds of the means of the estimates.
private theorem algLoss_estList {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
      algLoss η (estList ℓ n h) (fun _ ↦ 1) = roundSum (fun t h ω ↦
        ∑ i, exp3HedgeProb η (cumDrawEstimate ℓ t h) i * drawEstimate (ℓ t) ω i) n h
  | 0, _ => by simp [estList, algLoss, roundSum]
  | n + 1, h => by
    rw [estList, algLoss_append, algLoss_estList η ℓ n (Fin.init h), roundSum]
    congr 1
    simp only [algLoss, add_zero, roundLoss]
    have := roundLoss_estList η ℓ n (Fin.init h) (drawEstimate (ℓ n) (h (Fin.last n))) 1
    simp only [pow_one] at this
    exact this

-- The summed second moments of Hedge along a history.
private theorem algSq_estList {M : ℕ} (η : ℝ) (ℓ : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
      algSq η (estList ℓ n h) (fun _ ↦ 1) = roundSum (fun t h ω ↦
        ∑ i, exp3HedgeProb η (cumDrawEstimate ℓ t h) i * drawEstimate (ℓ t) ω i ^ 2) n h
  | 0, _ => by simp [estList, algSq, roundSum]
  | n + 1, h => by
    rw [estList, algSq_append, algSq_estList η ℓ n (Fin.init h), roundSum]
    congr 1
    simp only [algSq, add_zero, roundSq]
    exact roundLoss_estList η ℓ n (Fin.init h) (drawEstimate (ℓ n) (h (Fin.last n))) 2

-- For nonnegative losses the estimates are nonnegative.
private theorem nonneg_estList {M : ℕ} (ℓ : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ), (∀ t < n, ∀ i, 0 ≤ ℓ t i) → ∀ h : Fin n → Fin k × (Fin M → Fin k),
      Hedge.Nonneg (estList ℓ n h)
  | 0, _, _ => by simp [estList, Hedge.Nonneg]
  | n + 1, hℓ, h => by
    intro v hv i
    rw [estList, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact nonneg_estList ℓ n (fun t ht ↦ hℓ t (by omega)) (Fin.init h) v hv i
    · simp only [drawEstimate]
      split_ifs
      · exact mul_nonneg (hℓ n (by omega) i) (Nat.cast_nonneg _)
      · exact le_rfl

-- The sum of the estimates of one arm is its cumulative estimate.
private theorem roundSum_estimate {M : ℕ} (ℓ : ℕ → Fin k → ℝ) (i : Fin k) :
    ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
      roundSum (fun t _ ω ↦ drawEstimate (ℓ t) ω i) n h = expertLoss i (estList ℓ n h)
  | 0, _ => by simp [roundSum, estList, expertLoss]
  | n + 1, h => by
    rw [roundSum, roundSum_estimate ℓ i n (Fin.init h), estList]
    simp [expertLoss]

-- The sum of the losses of the arms played along a history.
private theorem roundSum_played {M : ℕ} (ℓ : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (h : Fin n → Fin k × (Fin M → Fin k)),
      roundSum (fun t _ ω ↦ ℓ t ω.1) n h = ∑ t : Fin n, ℓ t (h t).1
  | 0, _ => by simp [roundSum]
  | n + 1, h => by
    rw [roundSum, roundSum_played ℓ n (Fin.init h), Fin.sum_univ_castSucc]
    rfl

/-! ### The regret -/

-- The facts of one round at the exponential weights.
private theorem round_facts [NeZero k] {M : ℕ} (hM : 1 ≤ M) (η : ℝ) (S : Fin k → ℝ)
    (ℓ : Fin k → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1) (i₀ : Fin k) :
    ∑ ω : Fin k × (Fin M → Fin k), roundMass (exp3HedgeProb η S) ω * ℓ ω.1 ≤
      ∑ ω : Fin k × (Fin M → Fin k), roundMass (exp3HedgeProb η S) ω *
        ∑ i, exp3HedgeProb η S i * drawEstimate ℓ ω i + k / (Real.exp 1 * M) ∧
    ∑ ω : Fin k × (Fin M → Fin k), roundMass (exp3HedgeProb η S) ω * drawEstimate ℓ ω i₀ ≤
      ℓ i₀ ∧
    ∑ ω : Fin k × (Fin M → Fin k), roundMass (exp3HedgeProb η S) ω *
      ∑ i, exp3HedgeProb η S i * drawEstimate ℓ ω i ^ 2 ≤ 2 * k := by
  set p := exp3HedgeProb η S
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (exp3HedgeProb_pos η S j).le
  have hp1 : ∑ j, p j = 1 := sum_exp3HedgeProb η S
  have hle := le_one_of_sum hp0 hp1
  have swap : ∀ F : Fin k × (Fin M → Fin k) → Fin k → ℝ,
      ∑ ω : Fin k × (Fin M → Fin k), roundMass p ω * ∑ i, p i * F ω i =
        ∑ i, p i * ∑ ω : Fin k × (Fin M → Fin k), roundMass p ω * F ω i := by
    intro F
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun ω _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · have hL : ∑ ω : Fin k × (Fin M → Fin k), roundMass p ω * ℓ ω.1 = ∑ i, p i * ℓ i := by
      rw [sum_roundMass p (fun a _ ↦ ℓ a)]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_mul, sum_pi_prod_eq_one hp1, one_mul]
    rw [hL, swap]
    have := (draw_price hp0 hp1 M).1 hM ℓ fun i ↦ (hℓ i).2
    simp only [mul_sub, sum_sub_distrib] at this
    linarith
  · rw [(drawCount_spec hp0 hp1 M i₀ ℓ).2.2.2.2.1]
    have := pow_nonneg (by linarith [hle i₀] : 0 ≤ 1 - p i₀) M
    nlinarith [(hℓ i₀).1]
  · rw [swap]
    calc ∑ i, p i * ∑ ω : Fin k × (Fin M → Fin k), roundMass p ω * drawEstimate ℓ ω i ^ 2
        ≤ ∑ _i : Fin k, (2 : ℝ) := sum_le_sum fun i _ ↦ by
          have h6 := (drawCount_spec hp0 hp1 M i ℓ).2.2.2.2.2
          have : ℓ i ^ 2 ≤ 1 := by nlinarith [hℓ i]
          nlinarith [hp0 i, sq_nonneg (ℓ i)]
      _ = 2 * k := by simp [mul_comm]

/-- **For $k \ge 1$ arms, a cap $M \ge 1$, a learning rate $\eta > 0$ and losses in $[0, 1]$ fixed
in advance for $n$ rounds, exponential weights with draw-again estimates have expected regret at
most $\log k/\eta + \eta k n + k n/(eM)$.**

Let $k \ge 1$, $M \ge 1$, $\eta > 0$, $n \ge 0$ and losses $\ell_t(i) \in [0, 1]$ for $t < n$, fixed
in advance. In round $t$ the policy plays an arm $I_t$ drawn from $P_t(i) \propto e^{-\eta \hat
S_t(i)}$, draws $M$ more arms from $P_t$, observes only $\ell_t(I_t)$, and adds to $\hat S_t$ the
estimate $\ell_t(I_t) K_t$ at arm $I_t$, where $K_t$ is the number of redraws until $I_t$ comes
back, capped at $M$. Then

$$\mathbb{E} \sum_{t < n} \ell_t(I_t) - \min_i \sum_{t < n} \ell_t(i)
  \le \frac{\log k}{\eta} + \eta k n + \frac{k n}{e M}.$$

Source: the bias bound $k/(eM)$ per round is that of geometric resampling, whose regret with a
perturbed leader is bounded in G. Neu and G. Bartók, *An efficient algorithm for learning with
semi-bandit feedback*, Algorithmic Learning Theory (ALT 2013), Springer, 2013; G. Neu and G. Bartók,
*Importance weighting without importance weights: an efficient algorithm for combinatorial
semi-bandits*, Journal of Machine Learning Research 17 (2016); the bound along every history is the
second-order Hedge bound of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Eq. (11.14) and the proof of Theorem 11.2. Derived here: the bound for
exponential weights with these estimates and its constants, with its proof. -/
theorem drawAgainRegret_le [NeZero k] {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (ℓ : ℕ → Fin k → ℝ) (hℓ : ∀ t < n, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) :
    drawAgainRegret M η ℓ n ≤ Real.log k / η + η * k * n + k * n / (Real.exp 1 * M) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ ∑ t ∈ range n, ℓ t i)
  have hR := runMass_spec M η ℓ n
  set G1 : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ :=
    fun t _ ω ↦ ℓ t ω.1
  set G2 : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ :=
    fun t h ω ↦ ∑ i, exp3HedgeProb η (cumDrawEstimate ℓ t h) i * drawEstimate (ℓ t) ω i
  set G3 : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ :=
    fun t _ ω ↦ drawEstimate (ℓ t) ω i₀
  set G4 : (t : ℕ) → (Fin t → Fin k × (Fin M → Fin k)) → Fin k × (Fin M → Fin k) → ℝ :=
    fun t h ω ↦ ∑ i, exp3HedgeProb η (cumDrawEstimate ℓ t h) i * drawEstimate (ℓ t) ω i ^ 2
  have hA := sum_roundSum_le η ℓ G1 G2 (fun _ ↦ k / (Real.exp 1 * M)) n fun t ht h ↦
    (round_facts hM η _ (ℓ t) (hℓ t ht) i₀).1
  have hC := sum_roundSum_le η ℓ G3 (fun _ _ _ ↦ 0) (fun t ↦ ℓ t i₀) n fun t ht h ↦ by
    simp only [mul_zero, sum_const_zero, zero_add]
    exact (round_facts hM η _ (ℓ t) (hℓ t ht) i₀).2.1
  have hD := sum_roundSum_le η ℓ G4 (fun _ _ _ ↦ 0) (fun _ ↦ 2 * k) n fun t ht h ↦ by
    simp only [mul_zero, sum_const_zero, zero_add]
    exact (round_facts hM η _ (ℓ t) (hℓ t ht) i₀).2.2
  simp only [roundSum_zero, mul_zero, sum_const_zero, zero_add, sum_const, card_range,
    nsmul_eq_mul] at hA hC hD
  have hB : ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * roundSum G2 n h ≤
      ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * roundSum G3 n h +
        η / 2 * ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * roundSum G4 n h +
          Real.log k / η := by
    calc _ ≤ ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h *
          (roundSum G3 n h + η / 2 * roundSum G4 n h + Real.log k / η) :=
          sum_le_sum fun h _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hR.1 h)
            have := algLoss_le_half_sq hη (estList ℓ n h)
              (nonneg_estList ℓ n (fun t ht i ↦ (hℓ t ht i).1) h) i₀
            rw [algLoss_estList, algSq_estList, expertLoss_estList] at this
            have e3 : roundSum G3 n h = cumDrawEstimate ℓ n h i₀ := by
              rw [← expertLoss_estList]
              exact roundSum_estimate ℓ i₀ n h
            rw [e3]
            exact this
      _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hR.2, one_mul, mul_left_comm _ (η / 2),
            ← mul_sum]
  have hplay : drawAgainRegret M η ℓ n =
      ∑ h : Fin n → Fin k × (Fin M → Fin k), runMass η ℓ n h * roundSum G1 n h -
        ∑ t ∈ range n, ℓ t i₀ := by
    rw [drawAgainRegret, hi₀]
    simp only [G1, roundSum_played]
  rw [hplay]
  have hD' := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ η / 2)
  have e1 : η / 2 * (n * (2 * k)) = η * k * n := by ring
  have e2 : (n : ℝ) * (k / (Real.exp 1 * M)) = k * n / (Real.exp 1 * M) := by ring
  rw [e1] at hD'
  rw [e2] at hA
  linarith

-- The regret is `0` when in every round all arms have the same loss.
private theorem drawAgainRegret_eq_zero [NeZero k] (M : ℕ) (η : ℝ) {n : ℕ}
    (ℓ : ℕ → Fin k → ℝ) (hℓ : ∀ t < n, ∀ i j, ℓ t i = ℓ t j) : drawAgainRegret M η ℓ n = 0 := by
  have h1 : ∀ h : Fin n → Fin k × (Fin M → Fin k), ∑ t : Fin n, ℓ t (h t).1 =
      ∑ t ∈ range n, ℓ t 0 := fun h ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ ↦ hℓ t t.isLt _ _
  have h2 : (fun i ↦ ∑ t ∈ range n, ℓ t i) = fun _ ↦ ∑ t ∈ range n, ℓ t 0 :=
    funext fun i ↦ sum_congr rfl fun t ht ↦ hℓ t (mem_range.1 ht) _ _
  rw [drawAgainRegret, h2, inf'_const]
  simp only [h1, ← sum_mul, (runMass_spec M η ℓ n).2, one_mul, sub_self]

/-- **For $k \ge 1$ arms, losses in $[0, 1]$ fixed in advance for $n$ rounds, the learning rate
$\eta = \sqrt{\log k/(k n)}$ and a cap $M \ge 1$ with $M \ge \sqrt{k n/\log k}$, exponential weights
with draw-again estimates have expected regret at most $(2 + 1/e) \sqrt{k n \log k}$.**

Let $k \ge 1$, $n \ge 0$ and losses $\ell_t(i) \in [0, 1]$ for $t < n$, fixed in advance. Let $\eta
= \sqrt{\log k/(k n)}$ and let $M \ge 1$ be a natural number with $M \ge \sqrt{k n/\log k}$, the
quotients being read as $0$ when their denominators are $0$. Then the arms $I_t$ played by
exponential weights with draw-again estimates, learning rate $\eta$ and cap $M$ satisfy

$$\mathbb{E} \sum_{t < n} \ell_t(I_t) - \min_i \sum_{t < n} \ell_t(i)
  \le \Big(2 + \frac1e\Big) \sqrt{k n \log k}.$$

For $k = 1$ or $n = 0$ the bound is $0$.

Source: derived here, with its proof. -/
theorem drawAgainRegret_tuned [NeZero k] {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (ℓ : ℕ → Fin k → ℝ)
    (hℓ : ∀ t < n, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (hMn : √(k * n / Real.log k) ≤ M) :
    drawAgainRegret M (√(Real.log k / (k * n))) ℓ n ≤
      (2 + 1 / Real.exp 1) * √(k * n * Real.log k) := by
  have hrhs : 0 ≤ (2 + 1 / Real.exp 1) * √(k * n * Real.log k) := by positivity
  by_cases hdeg : k = 1 ∨ n = 0
  · rw [drawAgainRegret_eq_zero]
    · exact hrhs
    intro t ht i j
    rcases hdeg with hk | hn
    · subst hk
      rw [Subsingleton.elim i j]
    · omega
  push Not at hdeg
  obtain ⟨hk1, hn0⟩ := hdeg
  have hk2 : (2 : ℝ) ≤ k := by
    have : 2 ≤ k := by have := NeZero.ne k; omega
    exact_mod_cast this
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn0)
  set L := Real.log k with hLdef
  have hL : 0 < L := Real.log_pos (by linarith)
  set N : ℝ := k * n with hNdef
  have hN : 0 < N := by positivity
  set s := √(N * L) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hN hL)
  have hs : s ^ 2 = N * L := Real.sq_sqrt (mul_pos hN hL).le
  set η := √(L / N) with hηdef
  have hηs : η = s / N := by
    rw [hηdef, show L / N = (s / N) ^ 2 by rw [div_pow, hs]; field_simp]
    exact Real.sqrt_sq (div_nonneg hs0.le hN.le)
  have hη : 0 < η := by rw [hηs]; positivity
  set u := √(N / L) with hudef
  have hus : u = N / s := by
    rw [hudef, show N / L = (N / s) ^ 2 by rw [div_pow, hs]; field_simp]
    exact Real.sqrt_sq (div_nonneg hN.le hs0.le)
  have hu : 0 < u := by rw [hus]; positivity
  have h3 := drawAgainRegret_le hM hη ℓ hℓ
  have e1 : L / η = s := by
    rw [hηs, div_div_eq_mul_div, div_eq_iff hs0.ne']
    nlinarith [hs]
  have e2 : η * k * n = s := by
    rw [mul_assoc, ← hNdef, hηs]
    field_simp
  have e3 : (k : ℝ) * n / (Real.exp 1 * M) ≤ s / Real.exp 1 := by
    rw [← hNdef]
    calc N / (Real.exp 1 * M) ≤ N / (Real.exp 1 * u) :=
          div_le_div_of_nonneg_left hN.le (by positivity)
            (mul_le_mul_of_nonneg_left hMn (Real.exp_pos 1).le)
      _ = s / Real.exp 1 := by
          rw [hus]
          field_simp
  rw [e1, e2] at h3
  calc drawAgainRegret M η ℓ n ≤ s + s + (k : ℝ) * n / (Real.exp 1 * M) := h3
    _ ≤ s + s + s / Real.exp 1 := by linarith
    _ = (2 + 1 / Real.exp 1) * s := by ring

end Cslib.MachineLearning.Bandit.Adversarial.DrawAgain
