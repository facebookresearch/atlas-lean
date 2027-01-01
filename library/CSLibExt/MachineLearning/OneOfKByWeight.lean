/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.Analysis.MonotonePowerSumInequalities

/-!
# One of K answers, chosen by its weight

To sample from the best policy under a KL penalty one needs its normalizing constant. A cheap way
avoids it: draw $K$ answers from the reference $p$, give each one the weight $w = e^{r/\tau}$ of its
reward $r$ at the temperature $\tau$, and choose one of them with probability proportional to its
weight. With $K = 1$ this is the reference. How far is the chosen answer from the target
$p^* = p w/Z$, $Z = \sum_y p(y) w(y)$, for a finite $K$, and can more candidates make it worse?
Answers are finite in number, $p$ is a probability law and the weights are positive.

## Results

* `chosenLaw`: the law $L_K$ of the chosen answer, as a sum over the tuples of draws.
* `targetLaw`: the target law $p^* = p w/Z$.
* `chosenLaw_bounds`: $L_1 = p$; by symmetry, $L_K(y)$ is $K p(y)$ times the mean of
  $w(y)/(w(y) + S)$, with $S$ the sum of the weights of $K - 1$ independent draws; $L_K$ is a
  probability law and $p^*(y) K Z/(w(y) + (K - 1) Z) \le L_K(y) \le K p(y)$.
* `tvDist_chosenLaw_le`: the total variation distance from $p^*$ to $L_K$ is at most
  $(1/K) \sum_y p^*(y) (w(y)/Z - 1)_+ \le (\max w/Z)/K$, and $L_K \to p^*$.
* `chosenLaw_mean_mono`: more draws never hurt; the mean of every function that does not decrease
  with the weight does not decrease with $K$.

**Reading.** With one draw the chosen answer has the law of the reference, and with more and more
draws it comes close to the target: the distance is at most a constant over $K$, a constant that is
large when answers with a good part of the target's probability have weights that are large
compared with $Z$. An answer that the reference makes rare stays rare for a moderate $K$: it is
chosen with probability at most $K p(y)$, however large its weight. More candidates never lower the
mean weight of the chosen answer, nor its mean reward for $w = e^{r/\tau}$ with $\tau > 0$. Nothing
is claimed on continuous answers, learned rewards, or lower bounds on the distance.

## Implementation notes

The draws are tuples in `Fin K → Y`, and the law is a finite sum. The symmetry between the draws
comes from `Fin.insertNthEquiv`. The lower bound uses the tangent of $t \mapsto 1/t$ at the mean of
the sum of the weights. More draws never hurt because the mean over the draws left out one at a time
is at most the mean over all the draws, by the weighted Chebyshev inequality
`MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul`. The distance is
`MarkovMixing.tvDist`.

## References

* D. B. Rubin, *Using the SIR algorithm to simulate posterior distributions*, Bayesian Statistics 3,
  1988 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.OneOfKByWeight

open Finset Filter Topology
open MathlibExt.Probability.MarkovMixing (tvDist)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Law of one of $K$ samples, chosen by its weight.** Let $Y$ be a finite set, $p$ a real
function on $Y$, the reference law when it is a probability law, $w$ a weight function on $Y$ and
$K$ a natural number. Draw $K$ answers $Y_1, \dots, Y_K$ independently from $p$, then choose $Y_i$
with probability $w(Y_i)/\sum_j w(Y_j)$. The chosen answer has the law

$$L_K(y) = \sum_{x \in Y^K} \prod_i p(x_i) \sum_{i : x_i = y} \frac{w(y)}{\sum_j w(x_j)},$$

the sum over the tuples $x = (x_1, \dots, x_K)$ of the $K$ draws, each with its probability
$\prod_i p(x_i)$, of the probability of choosing an index $i$ with $x_i = y$. For $K = 0$ it is $0$.

Source: introduced here. Background: D. B. Rubin, *Using the SIR algorithm to simulate posterior
distributions*, Bayesian Statistics 3, 1988 (not read; unverified). -/
noncomputable def chosenLaw (p w : Y → ℝ) (K : ℕ) (y : Y) : ℝ :=
  ∑ x : Fin K → Y, (∏ i, p (x i)) * ∑ i, if x i = y then w y / ∑ j, w (x j) else 0

/-- **Target law.** For real functions $p$ and $w$ on a finite set $Y$ with $Z = \sum_y p(y) w(y)$,
the target law is $p^*(y) = p(y) w(y)/Z$, the law $p$ reweighted by $w$. For a reward $r$, a
temperature $\tau > 0$ and $w = e^{r/\tau}$, it is the policy that maximizes the expected reward
minus $\tau$ times the relative entropy to $p$.

Source: introduced here. -/
noncomputable def targetLaw (p w : Y → ℝ) (y : Y) : ℝ :=
  p y * w y / ∑ y', p y' * w y'

omit [DecidableEq Y] in
-- A sum over `n + 1` draws splits into the draw at `i` and the `n` others.
private theorem sum_insertNth (n : ℕ) (i : Fin (n + 1)) (F : (Fin (n + 1) → Y) → ℝ) :
    ∑ x : Fin (n + 1) → Y, F x = ∑ y, ∑ x : Fin n → Y, F (Fin.insertNth i y x) := by
  rw [← (Fin.insertNthEquiv (fun _ => Y) i).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype Y] [DecidableEq Y] in
-- The product of the probabilities of the draws, after inserting a draw at `i`.
private theorem prod_insertNth (p : Y → ℝ) {n : ℕ} (i : Fin (n + 1)) (y : Y) (x : Fin n → Y) :
    ∏ j, p ((Fin.insertNth i y x : Fin (n + 1) → Y) j) = p y * ∏ j, p (x j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype Y] [DecidableEq Y] in
-- The sum of the weights of the draws, after inserting a draw at `i`.
private theorem sum_insertNth_apply (w : Y → ℝ) {n : ℕ} (i : Fin (n + 1)) (y : Y)
    (x : Fin n → Y) : ∑ j, w ((Fin.insertNth i y x : Fin (n + 1) → Y) j) = w y + ∑ j, w (x j) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [DecidableEq Y] in
-- The probabilities of `n` independent draws sum to `1`.
private theorem sum_prod_eq_one {p : Y → ℝ} (hp1 : ∑ y, p y = 1) (n : ℕ) :
    ∑ x : Fin n → Y, ∏ j, p (x j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) y => p y)]
  simp [hp1]

omit [DecidableEq Y] in
-- The mean sum of the weights of `n` independent draws is `n` times the mean weight.
private theorem sum_prod_mul_sum {p : Y → ℝ} (hp1 : ∑ y, p y = 1) (w : Y → ℝ) (n : ℕ) :
    ∑ x : Fin n → Y, (∏ j, p (x j)) * ∑ j, w (x j) = n * ∑ y, p y * w y := by
  rcases n with _ | m
  · simp
  have h : ∀ i : Fin (m + 1), ∑ x : Fin (m + 1) → Y, (∏ j, p (x j)) * w (x i) =
      ∑ y, p y * w y := by
    intro i
    rw [sum_insertNth m i]
    simp only [prod_insertNth, Fin.insertNth_apply_same]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← mul_sum, sum_prod_eq_one hp1]
    ring
  calc ∑ x : Fin (m + 1) → Y, (∏ j, p (x j)) * ∑ j, w (x j) =
      ∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Y, (∏ j, p (x j)) * w (x i) := by
        simp_rw [mul_sum]
        exact sum_comm
    _ = _ := by
        rw [sum_congr rfl fun i _ => h i]
        simp

-- The mean of `g` under the chosen law is the mean of the weighted average of `g` over the draws.
private theorem sum_chosenLaw_mul (p w g : Y → ℝ) (K : ℕ) :
    ∑ y, chosenLaw p w K y * g y =
      ∑ x : Fin K → Y, (∏ i, p (x i)) * ((∑ i, w (x i) * g (x i)) / ∑ j, w (x j)) := by
  simp only [chosenLaw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  rw [sum_div]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]
  ring

omit [DecidableEq Y] in
-- The mean weight is positive.
private theorem sum_mul_pos {p w : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y, 0 < w y) : 0 < ∑ y, p y * w y := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < p y := by
    by_contra h
    push Not at h
    have := sum_nonpos fun y (_ : y ∈ univ) => h y
    linarith
  exact sum_pos' (fun y _ => mul_nonneg (hp y) (hw y).le) ⟨y₀, mem_univ _, mul_pos hy₀ (hw y₀)⟩

omit [DecidableEq Y] in
-- For two functions with the same total, the total variation distance is the sum of the
-- positive parts of their difference.
private theorem tvDist_eq_sum_max {μ ν : Y → ℝ} (h : ∑ y, μ y = ∑ y, ν y) :
    tvDist μ ν = ∑ y, max (μ y - ν y) 0 := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  have e : ∀ y, |μ y - ν y| = 2 * max (μ y - ν y) 0 - (μ y - ν y) := fun y => by
    rcases le_total 0 (μ y - ν y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [e, sum_sub_distrib, ← mul_sum, h, sub_self]
  ring

/-- **For a probability $p$, weights $w > 0$ and $K \ge 1$, the answer chosen among $K$ draws has a
probability law $L_K$ with $p^*(y) K Z/(w(y) + (K - 1) Z) \le L_K(y) \le K p(y)$, and one draw gives
$p$.** Let $Y$ be a finite set, $p$ and $w$ real functions on $Y$, $Z = \sum_y p(y) w(y)$, $p^*$ the
target law $p w/Z$ and $L_K$ the law of the answer chosen among $K$ draws. Then:

1. if $w > 0$, then $L_1 = p$;
2. for every natural number $n$ and every $y$, $L_{n+1}(y)$ is $(n + 1) p(y)$ times
   $\sum_{x \in Y^n} \bigl(\prod_j p(x_j)\bigr) w(y)/(w(y) + \sum_j w(x_j))$, an identity of real
   functions;
3. if $p \ge 0$, $\sum_y p(y) = 1$, $w > 0$ and $K \ge 1$, then $L_K$ is a probability law and
   $p^*(y) K Z/(w(y) + (K - 1) Z) \le L_K(y) \le K p(y)$ for every $y$.

Source: derived here. Background: D. B. Rubin, *Using the SIR algorithm to simulate posterior
distributions*, Bayesian Statistics 3, 1988 (not read; unverified). -/
theorem chosenLaw_bounds {p w : Y → ℝ} :
    ((∀ y, 0 < w y) → chosenLaw p w 1 = p) ∧
    (∀ (n : ℕ) (y : Y), chosenLaw p w (n + 1) y =
      (n + 1) * p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * (w y / (w y + ∑ j, w (x j)))) ∧
    ((∀ y, 0 ≤ p y) → ∑ y, p y = 1 → (∀ y, 0 < w y) → ∀ K : ℕ, 1 ≤ K →
      (∀ y, 0 ≤ chosenLaw p w K y) ∧ ∑ y, chosenLaw p w K y = 1 ∧
      ∀ y, targetLaw p w y * (K * ∑ y', p y' * w y') /
          (w y + (K - 1) * ∑ y', p y' * w y') ≤ chosenLaw p w K y ∧
        chosenLaw p w K y ≤ K * p y) := by
  -- the formula by symmetry
  have hsym : ∀ (n : ℕ) (y : Y), chosenLaw p w (n + 1) y =
      (n + 1) * p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * (w y / (w y + ∑ j, w (x j))) := by
    intro n y
    have h : ∀ i : Fin (n + 1), ∑ x : Fin (n + 1) → Y,
        (∏ j, p (x j)) * (if x i = y then w y / ∑ j, w (x j) else 0) =
        p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * (w y / (w y + ∑ j, w (x j))) := by
      intro i
      rw [sum_insertNth n i]
      simp only [prod_insertNth, sum_insertNth_apply, Fin.insertNth_apply_same, mul_ite,
        mul_zero]
      rw [sum_comm, sum_congr rfl fun x _ => sum_ite_eq' _ _ _]
      simp only [mem_univ, ↓reduceIte, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    simp only [chosenLaw, mul_sum]
    rw [sum_comm, sum_congr rfl fun i _ => h i]
    simp [mul_sum, mul_assoc]
  refine ⟨fun hw => ?_, hsym, fun hp hp1 hw K hK => ?_⟩
  · funext y
    rw [show (1 : ℕ) = 0 + 1 from rfl, hsym]
    simp [div_self (hw y).ne']
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  set Z := ∑ y', p y' * w y' with hZ
  have hZ0 : 0 < Z := sum_mul_pos hp hp1 hw
  have hprod : ∀ x : Fin n → Y, 0 ≤ ∏ j, p (x j) := fun x => prod_nonneg fun j _ => hp _
  have hS : ∀ x : Fin n → Y, 0 ≤ ∑ j, w (x j) := fun x => sum_nonneg fun j _ => (hw _).le
  refine ⟨fun y => ?_, ?_, fun y => ⟨?_, ?_⟩⟩
  · rw [hsym]
    exact mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) (hp y)) (sum_nonneg fun x _ =>
      mul_nonneg (hprod x) (div_nonneg (hw y).le (add_nonneg (hw y).le (hS x))))
  · have h := sum_chosenLaw_mul p w (fun _ => 1) (n + 1)
    simp only [mul_one] at h
    rw [h, ← sum_prod_eq_one hp1 (n + 1)]
    refine sum_congr rfl fun x _ => ?_
    rw [div_self (sum_pos (fun j _ => hw _) univ_nonempty).ne', mul_one]
  · -- the lower bound, from the tangent of `t ↦ 1 / t` at the mean
    rw [hsym]
    have hb : 0 < w y + n * Z :=
      add_pos_of_pos_of_nonneg (hw y) (mul_nonneg (Nat.cast_nonneg n) hZ0.le)
    have htan : ∀ x : Fin n → Y, 1 / (w y + n * Z) - (∑ j, w (x j) - n * Z) / (w y + n * Z) ^ 2 ≤
        1 / (w y + ∑ j, w (x j)) := by
      intro x
      have ha : 0 < w y + ∑ j, w (x j) := add_pos_of_pos_of_nonneg (hw y) (hS x)
      have he : 1 / (w y + ∑ j, w (x j)) - (1 / (w y + n * Z) -
          (∑ j, w (x j) - n * Z) / (w y + n * Z) ^ 2) =
          (∑ j, w (x j) - n * Z) ^ 2 / ((w y + ∑ j, w (x j)) * (w y + n * Z) ^ 2) := by
        field_simp
        ring
      have : 0 ≤ (∑ j, w (x j) - n * Z) ^ 2 / ((w y + ∑ j, w (x j)) * (w y + n * Z) ^ 2) := by
        positivity
      linarith
    have hmean : 1 / (w y + n * Z) ≤ ∑ x : Fin n → Y, (∏ j, p (x j)) / (w y + ∑ j, w (x j)) := by
      have hsum : ∑ x : Fin n → Y, (∏ j, p (x j)) *
          (1 / (w y + n * Z) - (∑ j, w (x j) - n * Z) / (w y + n * Z) ^ 2) = 1 / (w y + n * Z) := by
        have e : ∀ x : Fin n → Y, (∏ j, p (x j)) *
            (1 / (w y + n * Z) - (∑ j, w (x j) - n * Z) / (w y + n * Z) ^ 2) =
            (∏ j, p (x j)) * (1 / (w y + n * Z) + n * Z / (w y + n * Z) ^ 2) -
              (∏ j, p (x j)) * (∑ j, w (x j)) / (w y + n * Z) ^ 2 := fun x => by ring
        simp only [e, sum_sub_distrib, ← sum_mul, ← sum_div, sum_prod_eq_one hp1,
          sum_prod_mul_sum hp1]
        field_simp
        ring
      rw [← hsum]
      exact sum_le_sum fun x _ => by
        rw [div_eq_mul_one_div (∏ j, p (x j))]
        exact mul_le_mul_of_nonneg_left (htan x) (hprod x)
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [hcast, targetLaw, ← hZ]
    have hrhs : (n + 1 : ℝ) * p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * (w y / (w y + ∑ j, w (x j)))
        = (n + 1) * p y * w y * ∑ x : Fin n → Y, (∏ j, p (x j)) / (w y + ∑ j, w (x j)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    push_cast
    rw [hrhs]
    calc p y * w y / Z * ((n + 1) * Z) / (w y + n * Z) =
        (n + 1) * p y * w y * (1 / (w y + n * Z)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by have := hp y; have := hw y; positivity)
  · rw [hsym]
    push_cast
    calc (n + 1 : ℝ) * p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * (w y / (w y + ∑ j, w (x j))) ≤
        (n + 1) * p y * ∑ x : Fin n → Y, (∏ j, p (x j)) * 1 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
            (hprod x)) (by have := hp y; positivity)
          rw [div_le_one (add_pos_of_pos_of_nonneg (hw y) (hS x))]
          linarith [hS x]
      _ = (n + 1) * p y := by simp only [mul_one, sum_prod_eq_one hp1]

/-- **For a probability $p$ and weights $w > 0$, the total variation distance from the target to the
law of the answer chosen among $K \ge 1$ draws is at most $(1/K) \sum_y p^*(y) (w(y)/Z - 1)_+$, so
at most $(\max w/Z)/K$, and the law tends to the target as $K \to \infty$.** Let $Y$ be a finite
set, $p \ge 0$ with $\sum_y p(y) = 1$, $w > 0$, $Z = \sum_y p(y) w(y)$, $p^*$ the target law
$p w/Z$, $L_K$ the law of the answer chosen among $K$ draws,
$C = \sum_y p^*(y) \max(w(y)/Z - 1, 0)$, and $\frac12 \sum_y |p^*(y) - L_K(y)|$ the total variation
distance. Then:

1. for every $K \ge 1$, the total variation distance from $p^*$ to $L_K$ is at most $C/K$;
2. $C \le W/Z$ for every $W$ with $w \le W$;
3. $L_K(y) \to p^*(y)$ as $K \to \infty$, for every $y$.

Source: derived here. Background: D. B. Rubin, *Using the SIR algorithm to simulate posterior
distributions*, Bayesian Statistics 3, 1988 (not read; unverified). -/
theorem tvDist_chosenLaw_le {p w : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y, 0 < w y) :
    (∀ K : ℕ, 1 ≤ K → tvDist (targetLaw p w) (chosenLaw p w K) ≤
      (∑ y, targetLaw p w y * max (w y / ∑ y', p y' * w y' - 1) 0) / K) ∧
    (∀ W, (∀ y, w y ≤ W) →
      ∑ y, targetLaw p w y * max (w y / ∑ y', p y' * w y' - 1) 0 ≤ W / ∑ y', p y' * w y') ∧
    ∀ y, Tendsto (fun K : ℕ => chosenLaw p w K y) atTop (𝓝 (targetLaw p w y)) := by
  obtain ⟨-, -, h3⟩ := chosenLaw_bounds (p := p) (w := w)
  set Z := ∑ y', p y' * w y' with hZ
  have hZ0 : 0 < Z := sum_mul_pos hp hp1 hw
  have htn : ∀ y, 0 ≤ targetLaw p w y := fun y =>
    div_nonneg (mul_nonneg (hp y) (hw y).le) hZ0.le
  have hts : ∑ y, targetLaw p w y = 1 := by
    simp only [targetLaw, ← sum_div, ← hZ, div_self hZ0.ne']
  -- each positive part is at most the target times the excess weight, divided by `K`
  have hpt : ∀ K : ℕ, 1 ≤ K → ∀ y, max (targetLaw p w y - chosenLaw p w K y) 0 ≤
      targetLaw p w y * max (w y / Z - 1) 0 / K := by
    intro K hK y
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlow := ((h3 hp hp1 hw K hK).2.2 y).1
    have hD : 0 < w y + (K - 1) * Z :=
      add_pos_of_pos_of_nonneg (hw y) (mul_nonneg (by linarith) hZ0.le)
    refine max_le ?_ (div_nonneg (mul_nonneg (htn y) (le_max_right _ _)) hKpos.le)
    have e : targetLaw p w y - targetLaw p w y * (K * Z) / (w y + (K - 1) * Z) =
        targetLaw p w y * ((w y - Z) / (w y + (K - 1) * Z)) := by
      rw [mul_div_assoc', eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
      ring
    have key : targetLaw p w y * ((w y - Z) / (w y + (K - 1) * Z)) ≤
        targetLaw p w y * max (w y / Z - 1) 0 / K := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (htn y)
      rcases le_or_gt (w y) Z with hle | hlt
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le).trans
          (div_nonneg (le_max_right _ _) hKpos.le)
      · calc (w y - Z) / (w y + (K - 1) * Z) ≤ (w y - Z) / (K * Z) :=
              div_le_div_of_nonneg_left (by linarith) (mul_pos hKpos hZ0) (by nlinarith)
          _ = (w y / Z - 1) / K := by field_simp
          _ ≤ max (w y / Z - 1) 0 / K := div_le_div_of_nonneg_right (le_max_left _ _) hKpos.le
    linarith
  have htv : ∀ K : ℕ, 1 ≤ K → tvDist (targetLaw p w) (chosenLaw p w K) ≤
      (∑ y, targetLaw p w y * max (w y / Z - 1) 0) / K := by
    intro K hK
    rw [tvDist_eq_sum_max (hts.trans (h3 hp hp1 hw K hK).2.1.symm), sum_div]
    exact sum_le_sum fun y _ => hpt K hK y
  refine ⟨htv, fun W hW => ?_, fun y => ?_⟩
  · calc ∑ y, targetLaw p w y * max (w y / Z - 1) 0 ≤ ∑ y, targetLaw p w y * (W / Z) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (max_le (by
            rw [sub_le_iff_le_add]
            exact (div_le_div_of_nonneg_right (hW y) hZ0.le).trans (le_add_of_nonneg_right
              zero_le_one)) (div_nonneg ((hw y).le.trans (hW y)) hZ0.le)) (htn y)
      _ = W / Z := by rw [← sum_mul, hts, one_mul]
  · -- the limit, from the bound on the distance
    set C := ∑ y, targetLaw p w y * max (w y / Z - 1) 0
    have hb : ∀ K : ℕ, 1 ≤ K → ‖chosenLaw p w K y - targetLaw p w y‖ ≤ 2 * C / K := by
      intro K hK
      have h1 := htv K hK
      rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two] at h1
      have h2 : |targetLaw p w y - chosenLaw p w K y| ≤
          ∑ y', |targetLaw p w y' - chosenLaw p w K y'| :=
        single_le_sum (f := fun y' => |targetLaw p w y' - chosenLaw p w K y'|)
          (fun _ _ => abs_nonneg _) (mem_univ y)
      rw [Real.norm_eq_abs, abs_sub_comm, mul_div_assoc]
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
    filter_upwards [eventually_ge_atTop 1] with K hK using hb K hK

-- The average of `g` over the draws `x`, weighted by `w`.
private noncomputable def wavg (w g : Y → ℝ) {m : ℕ} (x : Fin m → Y) : ℝ :=
  (∑ i, w (x i) * g (x i)) / ∑ j, w (x j)

omit [Fintype Y] [DecidableEq Y] in
-- Leaving out each of `n + 2` draws in turn gives weighted averages whose sum is at most `n + 2`
-- times the weighted average of all the draws, when `g` does not decrease with the weight.
private theorem sum_wavg_le {w g : Y → ℝ} (hw : ∀ y, 0 < w y)
    (hg : ∀ y y', w y < w y' → g y ≤ g y') {n : ℕ} (x : Fin (n + 2) → Y) :
    ∑ i : Fin (n + 2), wavg w g (x ∘ Fin.succAbove i) ≤ (n + 2) * wavg w g x := by
  set S := ∑ j, w (x j) with hS
  set T := ∑ j, w (x j) * g (x j) with hT
  have hS0 : 0 < S := sum_pos (fun j _ => hw _) univ_nonempty
  have hrest : ∀ i, S - w (x i) = ∑ k, w (x (i.succAbove k)) := fun i => by
    rw [hS, Fin.sum_univ_succAbove _ i]
    ring
  have hrest0 : ∀ i, 0 < S - w (x i) := fun i => by
    rw [hrest]
    exact sum_pos (fun k _ => hw _) univ_nonempty
  have hdrop : ∀ i : Fin (n + 2), wavg w g (x ∘ Fin.succAbove i) =
      T / S - w (x i) * (S * g (x i) - T) * (1 / (S - w (x i))) / S := by
    intro i
    have hT' : T - w (x i) * g (x i) = ∑ k, w (x (i.succAbove k)) * g (x (i.succAbove k)) := by
      rw [hT, Fin.sum_univ_succAbove _ i]
      ring
    simp only [wavg, Function.comp_apply]
    rw [← hT', ← hrest]
    field_simp [(hrest0 i).ne', hS0.ne']
    ring
  have hmono : MonovaryOn (fun i => S * g (x i) - T) (fun i => 1 / (S - w (x i)))
      (univ : Finset (Fin (n + 2))) := by
    intro i _ j _ hij
    simp only at hij ⊢
    rw [one_div_lt_one_div (hrest0 i) (hrest0 j)] at hij
    have := hg (x i) (x j) (by linarith)
    nlinarith
  have hcheb := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
    (w := fun i => w (x i)) fun i _ => (hw _).le
  have hsum0 : ∑ i, w (x i) * (S * g (x i) - T) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← hS]
    have : ∑ i, w (x i) * (S * g (x i)) = S * T := by
      rw [hT, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  rw [hsum0, zero_mul] at hcheb
  have hnn : 0 ≤ ∑ i, w (x i) * (S * g (x i) - T) * (1 / (S - w (x i))) :=
    nonneg_of_mul_nonneg_right (by rwa [← hS] at hcheb) hS0
  rw [sum_congr rfl fun i _ => hdrop i, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_div]
  have : 0 ≤ (∑ i, w (x i) * (S * g (x i) - T) * (1 / (S - w (x i)))) / S := div_nonneg hnn hS0.le
  have hw' : wavg w g x = T / S := rfl
  rw [hw']
  push_cast
  linarith

-- One more candidate never lowers the mean of `g`, when `g` does not decrease with the weight.
private theorem mean_step {p w g : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y, 0 < w y) (hg : ∀ y y', w y < w y' → g y ≤ g y') (n : ℕ) :
    ∑ y, chosenLaw p w (n + 1) y * g y ≤ ∑ y, chosenLaw p w (n + 2) y * g y := by
  rw [sum_chosenLaw_mul, sum_chosenLaw_mul]
  change ∑ x : Fin (n + 1) → Y, (∏ i, p (x i)) * wavg w g x ≤
    ∑ x : Fin (n + 2) → Y, (∏ i, p (x i)) * wavg w g x
  -- leaving out one draw of `n + 2` gives `n + 1` draws
  have hout : ∀ i : Fin (n + 2), ∑ x : Fin (n + 2) → Y,
      (∏ j, p (x j)) * wavg w g (x ∘ Fin.succAbove i) =
        ∑ x : Fin (n + 1) → Y, (∏ j, p (x j)) * wavg w g x := by
    intro i
    rw [sum_insertNth (n + 1) i]
    have hc : ∀ (y : Y) (x : Fin (n + 1) → Y),
        (Fin.insertNth i y x : Fin (n + 2) → Y) ∘ i.succAbove = x := fun y x => by
      funext k
      simp [Fin.insertNth_apply_succAbove]
    simp only [prod_insertNth, hc, mul_assoc, ← mul_sum, ← sum_mul, hp1, one_mul]
  have hpos : (0 : ℝ) < n + 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (n + 2 : ℝ) * ∑ x : Fin (n + 1) → Y, (∏ i, p (x i)) * wavg w g x =
      ∑ x : Fin (n + 2) → Y,
        (∏ j, p (x j)) * ∑ i : Fin (n + 2), wavg w g (x ∘ Fin.succAbove i) := by
        symm
        calc ∑ x : Fin (n + 2) → Y, (∏ j, p (x j)) *
              ∑ i : Fin (n + 2), wavg w g (x ∘ Fin.succAbove i) =
            ∑ i : Fin (n + 2), ∑ x : Fin (n + 2) → Y,
              (∏ j, p (x j)) * wavg w g (x ∘ Fin.succAbove i) := by
              simp only [mul_sum]
              exact sum_comm
          _ = ∑ _i : Fin (n + 2), ∑ x : Fin (n + 1) → Y, (∏ j, p (x j)) * wavg w g x :=
              sum_congr rfl fun i _ => hout i
          _ = _ := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
    _ ≤ ∑ x : Fin (n + 2) → Y, (∏ j, p (x j)) * ((n + 2) * wavg w g x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_wavg_le hw hg x)
          (prod_nonneg fun j _ => hp _)
    _ = (n + 2 : ℝ) * ∑ x : Fin (n + 2) → Y, (∏ i, p (x i)) * wavg w g x := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring

/-- **More draws never hurt: for a probability $p$, weights $w > 0$ and every function $g$ that does
not decrease with the weight, the mean of $g$ under the law of the answer chosen among $K$ draws
does not decrease with $K \ge 1$.** Let $Y$ be a finite set, $p \ge 0$ with $\sum_y p(y) = 1$,
$w > 0$, $L_K$ the law of the answer chosen among $K$ draws, and $g$ a real function on $Y$ with
$g(y) \le g(y')$ whenever $w(y) < w(y')$. Then $\sum_y L_K(y) g(y) \le \sum_y L_{K'}(y) g(y)$ for
$1 \le K \le K'$.

Direct instances are the mean weight ($g = w$), the probability that the chosen weight is at least
$t$ ($g = 1$ where $w \ge t$ and $0$ elsewhere), and the mean reward ($g = r$) when $w = e^{r/\tau}$
with $\tau > 0$.

Source: derived here. Background: D. B. Rubin, *Using the SIR algorithm to simulate posterior
distributions*, Bayesian Statistics 3, 1988 (not read; unverified). -/
theorem chosenLaw_mean_mono {p w g : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y, 0 < w y) (hg : ∀ y y', w y < w y' → g y ≤ g y') {K K' : ℕ} (hK : 1 ≤ K)
    (hKK' : K ≤ K') : ∑ y, chosenLaw p w K y * g y ≤ ∑ y, chosenLaw p w K' y * g y := by
  induction K', hKK' using Nat.le_induction with
  | base => exact le_rfl
  | succ K' hK' ih =>
    obtain ⟨n, rfl⟩ : ∃ n, K' = n + 1 := ⟨K' - 1, by omega⟩
    exact ih.trans (mean_step hp hp1 hw hg n)

end Cslib.MachineLearning.OneOfKByWeight
