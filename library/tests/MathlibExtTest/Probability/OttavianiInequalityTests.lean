/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.OttavianiInequality
import MathlibExt.Probability.ClassicalLimitTheorems
import Mathlib.Probability.Independence.InfinitePi

/-!
# The largest partial sum against the last one: examples

Exact cases of the bounds for the largest partial sum of independent variables, each theorem of the
module called at least once:

* `two_fair_signs`: two fair signs with $s = t = 1$, where the strict form holds with equality and
  the weak form needs $a \ge 1$;
* `two_fair_signs_one_sided`: two fair signs with $s = 0$ and $t = 1$, the one-sided strict form
  with $a = 1/2$, with equality;
* `two_fair_signs_one_sided_weak`: two fair signs with $s = 1$ and $t = 0$, the one-sided weak form
  with $a = 1/2$, with equality;
* `max_abs_partial_sum_le_three_mul`: the bound
  $P(\max_{0 \le k \le n} |S_k| \ge 3u) \le 3 \max_{0 \le k \le n} P(|S_k| \ge u)$ from the
  two-sided bound;
* `up_then_down`: the values $1$ and $-1$ with $n = 2$ and $s = t = 1/2$, where every admissible $a$
  is at least $1$ and the bound says nothing;
* `one_variable`: $n = 1$;
* `zero_variables`: variables equal to $0$, for the bound with variances and for the convergence;
* `two_fair_signs_variance`: the bound with variances for two fair signs, with the Chebyshev step;
* `series_that_stops`: a series that converges in probability, and so almost surely.
-/

namespace MathlibExtTest.Probability.OttavianiInequality

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability.OttavianiInequality

-- The uniform law on the two sides of a coin.
private noncomputable def coin : Measure Bool := uniformOn Set.univ

-- The uniform law on the two sides of a coin is a probability law.
private instance isProbabilityMeasure_coin : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

-- Infinitely many independent fair coins.
private noncomputable def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

-- Infinitely many independent fair coins form a probability law.
private instance isProbabilityMeasure_coins : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

-- The sign of a coin: `1` for heads, `-1` for tails.
private def sgn (b : Bool) : ℝ := if b then 1 else -1

-- Each side of the coin has probability `1/2`.
private theorem coin_singleton (b : Bool) : coin {b} = 1 / 2 := by
  rw [coin, uniformOn_univ, Measure.count_singleton]
  simp

-- The law of the first two coins is the product of two uniform laws.
private theorem map_two : coins.map (fun ω => (ω 0, ω 1)) = coin.prod coin := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun ω : ℕ → Bool => (ω 0, ω 1)) ⁻¹' (s ×ˢ t) =
      Set.pi (({0, 1} : Finset ℕ) : Set ℕ) (fun i => if i = 0 then s else t) := by
    ext ω
    simp
  rw [hpre, coins]
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => coin) (s := ({0, 1} : Finset ℕ))
    (t := fun i => if i = 0 then s else t) fun i _ => by split_ifs <;> assumption).trans ?_
  simp

-- An event of the first two coins has probability (number of its pairs) / 4.
private theorem prob_two (p : Bool × Bool → Prop) [DecidablePred p] :
    coins.real {ω | p (ω 0, ω 1)} = ((univ.filter p).card : ℝ) / 4 := by
  have h1 : coins.real {ω | p (ω 0, ω 1)} = (coin.prod coin).real {x | p x} := by
    rw [← map_two, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet]
    rfl
  rw [h1]
  have hset : {x | p x} = ((univ.filter p : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
    ext
    simp
  have hs : ∀ x : Bool × Bool, (coin.prod coin).real {x} = 1 / 4 := fun x => by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, coin_singleton,
      coin_singleton]
    norm_num [ENNReal.toReal_div]
  rw [hset, ← sum_measureReal_singleton]
  simp only [hs, sum_const, nsmul_eq_mul]
  ring

-- An existential over `{1, 2}`.
private theorem exists_Icc_one_two (q : ℕ → Prop) : (∃ k ∈ Icc 1 2, q k) ↔ q 1 ∨ q 2 := by
  rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl]
  simp

-- Independence of the signs of the coins.
private theorem iIndepFun_sgn : iIndepFun (fun i (ω : ℕ → Bool) => sgn (ω i)) coins :=
  iIndepFun_infinitePi (P := fun _ => coin) (X := fun _ => sgn) fun _ => measurable_of_finite _

-- Independence of functions of the coins, one function for each coin.
private theorem iIndepFun_coins (f : ℕ → Bool → ℝ) :
    iIndepFun (fun i (ω : ℕ → Bool) => f i (ω i)) coins :=
  iIndepFun_infinitePi (P := fun _ => coin) (X := f) fun _ => measurable_of_finite _

-- A function of one coin has the mean of its two values.
private theorem integral_coin (f : Bool → ℝ) (i : ℕ) :
    ∫ ω, f (ω i) ∂coins = (f true + f false) / 2 := by
  have hmap : coins.map (fun ω => ω i) = coin := Measure.infinitePi_map_eval _ i
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, hmap, integral_fintype Integrable.of_finite,
    Fintype.sum_bool, measureReal_def, measureReal_def, coin_singleton, coin_singleton]
  norm_num [ENNReal.toReal_div]
  ring

/-- **For two fair signs, $s = 1$ and $t = 1$, the strict form of the two-sided bound holds with
$a = 0$ and with equality: $P(\max_{1 \le k \le 2} |S_k| \ge 2) = P(|S_2| \ge 1) = 1/2$, while the
weak form needs $a \ge 1$.** Let $\omega_0, \omega_1, \dots$ be independent fair coins, each heads
or tails with probability $1/2$, and $X_i = 1$ for heads and $-1$ for tails, with
$S_k = X_0 + \dots + X_{k-1}$. Then $P(|S_k| \ge 2 \text{ for some } 1 \le k \le 2) = 1/2$,
$P(|S_2| \ge 1) = 1/2$, $P(|S_2 - S_k| > 1) \le 0$ for $k = 1, 2$, $P(|S_2 - S_1| \ge 1) = 1$, and
$(1 - 0) \cdot \frac12 \le \frac12$. -/
theorem two_fair_signs :
    coins.real {ω | ∃ k ∈ Icc 1 2, (1 : ℝ) + 1 ≤ ‖∑ i ∈ range k, sgn (ω i)‖} = 1 / 2 ∧
    coins.real {ω | (1 : ℝ) ≤ ‖∑ i ∈ range 2, sgn (ω i)‖} = 1 / 2 ∧
    (∀ k ∈ Icc 1 2,
      coins.real {ω | (1 : ℝ) < ‖∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i)‖} ≤ 0) ∧
    coins.real {ω | (1 : ℝ) ≤ ‖∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 1, sgn (ω i)‖} = 1 ∧
    (1 - 0) * coins.real {ω | ∃ k ∈ Icc 1 2, (1 : ℝ) + 1 ≤ ‖∑ i ∈ range k, sgn (ω i)‖} ≤
      coins.real {ω | (1 : ℝ) ≤ ‖∑ i ∈ range 2, sgn (ω i)‖} := by
  have hmax : {ω : ℕ → Bool | ∃ k ∈ Icc 1 2, (1 : ℝ) + 1 ≤ ‖∑ i ∈ range k, sgn (ω i)‖} =
      {ω | (fun x : Bool × Bool => x.1 = x.2) (ω 0, ω 1)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_Icc_one_two]
    simp only [sum_range_succ, sum_range_zero, zero_add, Real.norm_eq_abs]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have hlast : {ω : ℕ → Bool | (1 : ℝ) ≤ ‖∑ i ∈ range 2, sgn (ω i)‖} =
      {ω | (fun x : Bool × Bool => x.1 = x.2) (ω 0, ω 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, zero_add, Real.norm_eq_abs]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have hhalf : coins.real {ω | (fun x : Bool × Bool => x.1 = x.2) (ω 0, ω 1)} = 1 / 2 := by
    have h2 := prob_two (fun x : Bool × Bool => x.1 = x.2)
    rw [h2, show (univ.filter fun x : Bool × Bool => x.1 = x.2).card = 2 from rfl]
    norm_num
  have hyp : ∀ k ∈ Icc 1 2,
      coins.real {ω | (1 : ℝ) < ‖∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i)‖} ≤ 0 := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 := by
      rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl] at hk
      simpa using hk
    have hempty : {ω : ℕ → Bool |
        (1 : ℝ) < ‖∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rcases hk' with rfl | rfl <;>
        simp only [sum_range_succ, sum_range_zero, zero_add, Real.norm_eq_abs] <;>
        cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
    rw [hempty, measureReal_empty]
  have hone : {ω : ℕ → Bool |
      (1 : ℝ) ≤ ‖∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 1, sgn (ω i)‖} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sum_range_succ, sum_range_zero,
      zero_add, Real.norm_eq_abs]
    cases h1 : ω 1 <;> norm_num [sgn]
  have h := (max_norm_partial_sum_le (fun i => (measurable_of_finite sgn).comp
    (measurable_pi_apply i)) iIndepFun_sgn 2 1 1 0).2 hyp
  refine ⟨by rw [hmax, hhalf], by rw [hlast, hhalf], hyp, by rw [hone, probReal_univ], h⟩

/-- **For two fair signs, $s = 0$ and $t = 1$, the strict form of the one-sided bound holds with
$a = 1/2$ and with equality: $\frac12 P(\max_{1 \le k \le 2} S_k \ge 1) = \frac14 = P(S_2 \ge 1)$.**
Let $\omega_0, \omega_1, \dots$ be independent fair coins, each heads or tails with probability
$1/2$, and $X_i = 1$ for heads and $-1$ for tails, with $S_k = X_0 + \dots + X_{k-1}$. Then
$P(S_k \ge 1 \text{ for some } 1 \le k \le 2) = 1/2$, $P(S_2 \ge 1) = 1/4$,
$P(S_2 - S_k < 0) \le 1/2$ for $k = 1, 2$, and $(1 - \frac12) \cdot \frac12 \le \frac14$. -/
theorem two_fair_signs_one_sided :
    coins.real {ω | ∃ k ∈ Icc 1 2, (0 : ℝ) + 1 ≤ ∑ i ∈ range k, sgn (ω i)} = 1 / 2 ∧
    coins.real {ω | (1 : ℝ) ≤ ∑ i ∈ range 2, sgn (ω i)} = 1 / 4 ∧
    (∀ k ∈ Icc 1 2,
      coins.real {ω | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i) < -0} ≤ 1 / 2) ∧
    (1 - 1 / 2) * coins.real {ω | ∃ k ∈ Icc 1 2, (0 : ℝ) + 1 ≤ ∑ i ∈ range k, sgn (ω i)} ≤
      coins.real {ω | (1 : ℝ) ≤ ∑ i ∈ range 2, sgn (ω i)} := by
  have hmax : {ω : ℕ → Bool | ∃ k ∈ Icc 1 2, (0 : ℝ) + 1 ≤ ∑ i ∈ range k, sgn (ω i)} =
      {ω | (fun x : Bool × Bool => x.1 = true) (ω 0, ω 1)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_Icc_one_two]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have hlast : {ω : ℕ → Bool | (1 : ℝ) ≤ ∑ i ∈ range 2, sgn (ω i)} =
      {ω | (fun x : Bool × Bool => x.1 = true ∧ x.2 = true) (ω 0, ω 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, zero_add]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have h1 : coins.real {ω | (fun x : Bool × Bool => x.1 = true) (ω 0, ω 1)} = 1 / 2 := by
    rw [prob_two (fun x : Bool × Bool => x.1 = true),
      show (univ.filter fun x : Bool × Bool => x.1 = true).card = 2 from rfl]
    norm_num
  have h2 : coins.real {ω | (fun x : Bool × Bool => x.1 = true ∧ x.2 = true) (ω 0, ω 1)} =
      1 / 4 := by
    rw [prob_two (fun x : Bool × Bool => x.1 = true ∧ x.2 = true),
      show (univ.filter fun x : Bool × Bool => x.1 = true ∧ x.2 = true).card = 1 from rfl]
    norm_num
  have hyp : ∀ k ∈ Icc 1 2,
      coins.real {ω | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i) < -0} ≤ 1 / 2 := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 := by
      rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl] at hk
      simpa using hk
    rcases hk' with rfl | rfl
    · have hset : {ω : ℕ → Bool | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 1, sgn (ω i) < -0} =
          {ω | (fun x : Bool × Bool => x.2 = false) (ω 0, ω 1)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, zero_add]
        cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
      rw [hset, prob_two (fun x : Bool × Bool => x.2 = false),
        show (univ.filter fun x : Bool × Bool => x.2 = false).card = 2 from rfl]
      norm_num
    · have hset : {ω : ℕ → Bool | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 2, sgn (ω i) < -0} =
          ∅ := by
        ext ω
        simp
      rw [hset, measureReal_empty]
      norm_num
  have h := (max_partial_sum_le (fun i => (measurable_of_finite sgn).comp
    (measurable_pi_apply i)) iIndepFun_sgn 2 0 1 (1 / 2)).2 hyp
  exact ⟨by rw [hmax, h1], by rw [hlast, h2], hyp, h⟩

/-- **For two fair signs, $s = 1$, $t = 0$ and $a = 1/2$, the weak form of the one-sided bound holds
with equality: $P(S_2 - S_1 \le -1) = 1/2$ and
$\frac12 P(\max_{1 \le k \le 2} S_k \ge 1) = P(S_2 > 0) = 1/4$.** Let $\omega_0, \omega_1, \dots$ be
independent fair coins, each heads or tails with probability $1/2$, and $X_i = 1$ for heads and $-1$
for tails, with $S_k = X_0 + \dots + X_{k-1}$. Then $P(S_2 - S_1 \le -1) = 1/2$,
$P(S_2 - S_k \le -1) \le 1/2$ for $k = 1, 2$,
$P(S_k \ge 1 + 0 \text{ for some } 1 \le k \le 2) = 1/2$, $P(S_2 > 0) = 1/4$, and
$(1 - \frac12) \cdot \frac12 \le \frac14$. -/
theorem two_fair_signs_one_sided_weak :
    coins.real {ω | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 1, sgn (ω i) ≤ -1} = 1 / 2 ∧
    (∀ k ∈ Icc 1 2,
      coins.real {ω | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i) ≤ -1} ≤ 1 / 2) ∧
    coins.real {ω | ∃ k ∈ Icc 1 2, (1 : ℝ) + 0 ≤ ∑ i ∈ range k, sgn (ω i)} = 1 / 2 ∧
    coins.real {ω | (0 : ℝ) < ∑ i ∈ range 2, sgn (ω i)} = 1 / 4 ∧
    (1 - 1 / 2) * coins.real {ω | ∃ k ∈ Icc 1 2, (1 : ℝ) + 0 ≤ ∑ i ∈ range k, sgn (ω i)} ≤
      coins.real {ω | (0 : ℝ) < ∑ i ∈ range 2, sgn (ω i)} := by
  have hmax : {ω : ℕ → Bool | ∃ k ∈ Icc 1 2, (1 : ℝ) + 0 ≤ ∑ i ∈ range k, sgn (ω i)} =
      {ω | (fun x : Bool × Bool => x.1 = true) (ω 0, ω 1)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_Icc_one_two]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have hlast : {ω : ℕ → Bool | (0 : ℝ) < ∑ i ∈ range 2, sgn (ω i)} =
      {ω | (fun x : Bool × Bool => x.1 = true ∧ x.2 = true) (ω 0, ω 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, zero_add]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have hone : {ω : ℕ → Bool | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 1, sgn (ω i) ≤ -1} =
      {ω | (fun x : Bool × Bool => x.2 = false) (ω 0, ω 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, zero_add]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [sgn]
  have h1 : coins.real {ω | (fun x : Bool × Bool => x.1 = true) (ω 0, ω 1)} = 1 / 2 := by
    rw [prob_two (fun x : Bool × Bool => x.1 = true),
      show (univ.filter fun x : Bool × Bool => x.1 = true).card = 2 from rfl]
    norm_num
  have h2 : coins.real {ω | (fun x : Bool × Bool => x.1 = true ∧ x.2 = true) (ω 0, ω 1)} =
      1 / 4 := by
    rw [prob_two (fun x : Bool × Bool => x.1 = true ∧ x.2 = true),
      show (univ.filter fun x : Bool × Bool => x.1 = true ∧ x.2 = true).card = 1 from rfl]
    norm_num
  have h3 : coins.real {ω | (fun x : Bool × Bool => x.2 = false) (ω 0, ω 1)} = 1 / 2 := by
    rw [prob_two (fun x : Bool × Bool => x.2 = false),
      show (univ.filter fun x : Bool × Bool => x.2 = false).card = 2 from rfl]
    norm_num
  have hyp : ∀ k ∈ Icc 1 2,
      coins.real {ω | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range k, sgn (ω i) ≤ -1} ≤ 1 / 2 := by
    intro k hk
    have hk' : k = 1 ∨ k = 2 := by
      rw [show Icc 1 2 = ({1, 2} : Finset ℕ) from rfl] at hk
      simpa using hk
    rcases hk' with rfl | rfl
    · rw [hone, h3]
    · have hset : {ω : ℕ → Bool | ∑ i ∈ range 2, sgn (ω i) - ∑ i ∈ range 2, sgn (ω i) ≤ -1} =
          ∅ := by
        ext ω
        simp
      rw [hset, measureReal_empty]
      norm_num
  have h := (max_partial_sum_le (fun i => (measurable_of_finite sgn).comp
    (measurable_pi_apply i)) iIndepFun_sgn 2 1 0 (1 / 2)).1 hyp
  exact ⟨by rw [hone, h3], hyp, by rw [hmax, h1], by rw [hlast, h2], h⟩

/-- **For independent real random variables, a natural number $n$ and a real number $u$, the
probability that $|S_k| \ge 3u$ for some $0 \le k \le n$ is at most
$3 \max_{0 \le k \le n} P(|S_k| \ge u)$, from the two-sided bound with $s = 2u$, $t = u$ and
$a = 2 \max_{0 \le k \le n} P(|S_k| \ge u)$.** Let $X_0, X_1, \dots$ be independent real random
variables on a probability space $(\Omega, P)$, $S_k = X_0 + \dots + X_{k-1}$, $n$ a natural number
and $u$ a real number, and let $M = \max_{0 \le k \le n} P(|S_k| \ge u)$. Then $$P\bigl(|S_k| \ge 3u
\text{ for some } 0 \le k \le n\bigr) \le 3M.$$ For $u \le 0$ the term $k = 0$ gives $M = 1$. -/
theorem max_abs_partial_sum_le_three_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (n : ℕ) (u : ℝ) :
    P {ω | ∃ k ∈ Finset.range (n + 1), 3 * u ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
      3 * (⨆ k ∈ Finset.range (n + 1), P {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|}) := by
  set M : ENNReal := ⨆ k ∈ Finset.range (n + 1), P {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|}
    with hM_def
  have hle : ∀ k ∈ Finset.range (n + 1), P {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|} ≤ M :=
    fun k hk => le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
      P {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|}) k hk
  have hM1 : M ≤ 1 := iSup₂_le fun k _ => prob_le_one
  have hMtop : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM1
  rcases le_or_gt u 0 with hu | hu
  · -- for `u ≤ 0` the term `k = 0` has probability one
    have h0 : P {ω | u ≤ |∑ i ∈ Finset.range 0, X i ω|} = 1 := by
      simp [hu]
    have hM : 1 ≤ M := h0 ▸ hle 0 (by simp)
    calc _ ≤ 1 := prob_le_one
      _ ≤ 3 * 1 := by norm_num
      _ ≤ 3 * M := by gcongr
  · set m : ℝ := M.toReal with hm_def
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    have hreal : ∀ k ∈ Finset.range (n + 1),
        P.real {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|} ≤ m := fun k hk =>
      ENNReal.toReal_mono hMtop (hle k hk)
    have hn : n ∈ Finset.range (n + 1) := Finset.self_mem_range_succ n
    -- every later sum is above `2u` with probability at most `2m`
    have hcond : ∀ k ∈ Icc 1 n, P.real {ω | 2 * u <
        ‖∑ i ∈ Finset.range n, X i ω - ∑ i ∈ Finset.range k, X i ω‖} ≤ 2 * m := by
      intro k hk
      have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by
        have := (Finset.mem_Icc.1 hk).2
        omega)
      calc P.real {ω | 2 * u < ‖∑ i ∈ Finset.range n, X i ω - ∑ i ∈ Finset.range k, X i ω‖}
          ≤ P.real ({ω | u ≤ |∑ i ∈ Finset.range n, X i ω|} ∪
              {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|}) := by
            refine measureReal_mono (fun ω hω => ?_)
            by_contra hne
            simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne hω
            have htri := norm_sub_le (∑ i ∈ Finset.range n, X i ω)
              (∑ i ∈ Finset.range k, X i ω)
            simp only [Real.norm_eq_abs] at htri hω
            linarith
        _ ≤ P.real {ω | u ≤ |∑ i ∈ Finset.range n, X i ω|} +
              P.real {ω | u ≤ |∑ i ∈ Finset.range k, X i ω|} := measureReal_union_le _ _
        _ ≤ 2 * m := by linarith [hreal n hn, hreal k hk']
    have h := (max_norm_partial_sum_le hX hIndep n (2 * u) u (2 * m)).2 hcond
    have hset : {ω | ∃ k ∈ Finset.range (n + 1), 3 * u ≤ |∑ i ∈ Finset.range k, X i ω|} =
        {ω | ∃ k ∈ Icc 1 n, 2 * u + u ≤ ‖∑ i ∈ Finset.range k, X i ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_range, Finset.mem_Icc, Real.norm_eq_abs]
      constructor
      · rintro ⟨k, hk, hk3⟩
        refine ⟨k, ⟨Nat.pos_of_ne_zero fun h0 => ?_, by omega⟩, by linarith⟩
        subst h0
        simp only [Finset.range_zero, Finset.sum_empty, abs_zero] at hk3
        linarith
      · rintro ⟨k, ⟨_, hk⟩, hk3⟩
        exact ⟨k, by omega, by linarith⟩
    have hlast : P.real {ω | u ≤ ‖∑ i ∈ Finset.range n, X i ω‖} ≤ m := by
      simpa only [Real.norm_eq_abs] using hreal n hn
    set x := P.real {ω | ∃ k ∈ Icc 1 n, 2 * u + u ≤ ‖∑ i ∈ Finset.range k, X i ω‖} with hx
    have hx1 : x ≤ 1 := measureReal_le_one
    have hx3 : x ≤ 3 * m := by nlinarith
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, ← hx,
      ← ENNReal.ofReal_toReal hMtop, ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hx3

-- The values `1, -1, 0, 0, …`.
private def upDown (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

/-- **For the values $X_0 = 1$, $X_1 = -1$ and $X_i = 0$ for $i \ge 2$, $s = t = 1/2$ and $n = 2$,
the condition of the two-sided bound holds exactly when $a \ge 1$, the largest partial sum reaches
$1$ for sure and the last one is $0$, so that the bound says nothing.** Let
$S_k = X_0 + \dots + X_{k-1}$ on any probability space, here the space of the coins. Then for every
real $a$: $P(|S_2 - S_k| \ge 1/2) \le a$ for $k = 1, 2$ exactly when $a \ge 1$;
$P(|S_k| \ge 1 \text{ for some } 1 \le k \le 2) = 1$; $P(|S_2| > 1/2) = 0$; and
$(1 - 1) \cdot 1 \le 0$. -/
theorem up_then_down (a : ℝ) :
    ((∀ k ∈ Icc 1 2, coins.real {_ω : ℕ → Bool |
      (1 / 2 : ℝ) ≤ ‖∑ i ∈ range 2, upDown i - ∑ i ∈ range k, upDown i‖} ≤ a) ↔ 1 ≤ a) ∧
    coins.real {_ω : ℕ → Bool | ∃ k ∈ Icc 1 2,
      (1 / 2 : ℝ) + 1 / 2 ≤ ‖∑ i ∈ range k, upDown i‖} = 1 ∧
    coins.real {_ω : ℕ → Bool | (1 / 2 : ℝ) < ‖∑ i ∈ range 2, upDown i‖} = 0 ∧
    (1 - 1) * coins.real {_ω : ℕ → Bool | ∃ k ∈ Icc 1 2,
      (1 / 2 : ℝ) + 1 / 2 ≤ ‖∑ i ∈ range k, upDown i‖} ≤
      coins.real {_ω : ℕ → Bool | (1 / 2 : ℝ) < ‖∑ i ∈ range 2, upDown i‖} := by
  have hs1 : ∑ i ∈ range 1, upDown i = 1 := by simp [upDown]
  have hs2 : ∑ i ∈ range 2, upDown i = 0 := by simp [upDown, sum_range_succ]
  have hyp1 : coins.real {_ω : ℕ → Bool |
      (1 / 2 : ℝ) ≤ ‖∑ i ∈ range 2, upDown i - ∑ i ∈ range 1, upDown i‖} = 1 := by
    rw [hs1, hs2]
    norm_num
  have hyp2 : coins.real {_ω : ℕ → Bool |
      (1 / 2 : ℝ) ≤ ‖∑ i ∈ range 2, upDown i - ∑ i ∈ range 2, upDown i‖} = 0 := by
    norm_num
  have hmax : coins.real {_ω : ℕ → Bool | ∃ k ∈ Icc 1 2,
      (1 / 2 : ℝ) + 1 / 2 ≤ ‖∑ i ∈ range k, upDown i‖} = 1 := by
    have hset : {_ω : ℕ → Bool | ∃ k ∈ Icc 1 2,
        (1 / 2 : ℝ) + 1 / 2 ≤ ‖∑ i ∈ range k, upDown i‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨1, by decide, by rw [hs1]; norm_num⟩
    rw [hset, probReal_univ]
  have hlast : coins.real {_ω : ℕ → Bool | (1 / 2 : ℝ) < ‖∑ i ∈ range 2, upDown i‖} = 0 := by
    rw [hs2]
    norm_num
  have h := (max_norm_partial_sum_le (P := coins) (X := fun i (_ : ℕ → Bool) => upDown i)
    (fun i => measurable_const) (iIndepFun_coins fun i _ => upDown i) 2 (1 / 2) (1 / 2) 1).1
    fun k _ => measureReal_le_one
  refine ⟨⟨fun ha => ?_, fun ha k _ => measureReal_le_one.trans ha⟩, hmax, hlast, h⟩
  have := ha 1 (by decide)
  rwa [hyp1] at this

/-- **For one variable, $n = 1$ and $s > 0$, the two-sided bound with $a = 0$ reads
$P(|X_0| \ge s + t) \le P(|X_0| > t)$.** Let $X_0, X_1, \dots$ be independent real random variables
on a probability space $(\Omega, P)$, $s > 0$ and $t$ real. Then
$P(|X_0| \ge s + t) \le P(|X_0| > t)$, from the bound with $n = 1$, where the later sum
$S_1 - S_1 = 0$ has absolute value at least $s$ with probability $0$. -/
theorem one_variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {s : ℝ} (hs : 0 < s)
    (t : ℝ) :
    P.real {ω | s + t ≤ |X 0 ω|} ≤ P.real {ω | t < |X 0 ω|} := by
  have h := (max_norm_partial_sum_le hX hind 1 s t 0).1 fun k hk => by
    obtain rfl : k = 1 := by simpa using hk
    simp [not_le.2 hs]
  have hset : {ω | ∃ k ∈ Icc 1 1, s + t ≤ ‖∑ i ∈ range k, X i ω‖} = {ω | s + t ≤ |X 0 ω|} := by
    ext ω
    simp
  rw [hset] at h
  simpa using h

/-- **For variables equal to $0$, the bound with variances holds with $v = 0$ for every $n$ and $t$,
and the partial sums converge to $0$ almost surely.** Let $X_i = 0$ for every $i$. Then for every
natural number $n$ and real $t$,
$P(|S_k| \ge \sqrt{2 \cdot 0} + t \text{ for some } 1 \le k \le n) \le 2P(|S_n| \ge t)$, and
$S_n \to 0$ almost surely, from convergence in probability. -/
theorem zero_variables (n : ℕ) (t : ℝ) :
    coins.real {_ω : ℕ → Bool | ∃ k ∈ Icc 1 n, √(2 * 0) + t ≤ |∑ _i ∈ range k, (0 : ℝ)|} ≤
      2 * coins.real {_ω : ℕ → Bool | t ≤ |∑ _i ∈ range n, (0 : ℝ)|} ∧
    ∀ᵐ ω ∂coins, Tendsto (fun n => ∑ i ∈ range n, (fun (_ : ℕ) (_ : ℕ → Bool) => (0 : ℝ)) i ω)
      atTop (𝓝 0) := by
  refine ⟨max_partial_sum_le_of_variance (P := coins) (X := fun _ _ => (0 : ℝ))
    (fun _ => measurable_const) (fun _ => memLp_const 0) (iIndepFun_coins fun _ _ => 0)
    (fun _ => by simp) n (by simp) t, ?_⟩
  have hin : TendstoInMeasure coins (fun n ω => ∑ i ∈ range n,
      (fun (_ : ℕ) (_ : ℕ → Bool) => (0 : ℝ)) i ω) atTop (fun _ => 0) := fun ε hε => by
    simp only [sum_const_zero, edist_self]
    simp [not_le.2 hε]
  exact ae_tendsto_of_tendstoInMeasure (fun _ => measurable_const)
    (iIndepFun_coins fun _ _ => 0) hin

/-- **For two fair signs, $v = 2$ and $t = 1$, the step $a = 1/2$ comes from Chebyshev's bound
$P(|X_1| > 2) \le 1/4$, and the bound with variances gives
$P(\max_{1 \le k \le 2} |S_k| \ge 3) \le 2P(|S_2| \ge 1)$.** Let $\omega_0, \omega_1, \dots$ be
independent fair coins, each heads or tails with probability $1/2$, and $X_i = 1$ for heads and $-1$
for tails, with $S_k = X_0 + \dots + X_{k-1}$. Then $\mathbb{E}[X_1] = 0$, the variance of $X_1$ is
$1$, $P(|X_1 - \mathbb{E}[X_1]| > \sqrt{4}) \le 1/4$, and
$P(|S_k| \ge \sqrt{4} + 1 \text{ for some } 1 \le k \le 2) \le 2 P(|S_2| \ge 1)$. -/
theorem two_fair_signs_variance :
    ∫ ω, sgn (ω 1) ∂coins = 0 ∧ Var[fun ω => sgn (ω 1); coins] = 1 ∧
    coins.real {ω | √(2 * 2) < |sgn (ω 1) - ∫ ω', sgn (ω' 1) ∂coins|} ≤ 1 / 4 ∧
    coins.real {ω | ∃ k ∈ Icc 1 2, √(2 * 2) + 1 ≤ |∑ i ∈ range k, sgn (ω i)|} ≤
      2 * coins.real {ω | 1 ≤ |∑ i ∈ range 2, sgn (ω i)|} := by
  have hmean : ∀ i, ∫ ω, sgn (ω i) ∂coins = 0 := fun i => by
    rw [integral_coin sgn i]
    norm_num [sgn]
  have hsq : ∀ i, ∫ ω, sgn (ω i) ^ 2 ∂coins = 1 := fun i => by
    rw [integral_coin (fun b => sgn b ^ 2) i]
    norm_num [sgn]
  have hm : ∀ i, Measurable fun ω : ℕ → Bool => sgn (ω i) := fun i =>
    (measurable_of_finite sgn).comp (measurable_pi_apply i)
  have hL2 : ∀ i, MemLp (fun ω : ℕ → Bool => sgn (ω i)) 2 coins := fun i =>
    MemLp.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      cases ω i <;> norm_num [sgn])
  have hvar : Var[fun ω => sgn (ω 1); coins] = 1 := by
    rw [variance_of_integral_eq_zero (hm 1).aemeasurable (hmean 1)]
    exact hsq 1
  have hcheb := CDIS.chebyshev_abs_sub (hL2 1) (a := √(2 * 2)) (by positivity)
  rw [hvar, Real.sq_sqrt (by norm_num)] at hcheb
  refine ⟨hmean 1, hvar, by linarith, ?_⟩
  exact max_partial_sum_le_of_variance hm hL2 iIndepFun_sgn hmean 2
    (by simp [hsq]) 1

/-- **For the series of two fair signs followed by zeros, the partial sums converge in probability,
hence almost surely, to $X_0 + X_1$.** Let $\omega_0, \omega_1, \dots$ be independent fair coins,
$X_i = 1$ for heads and $-1$ for tails of $\omega_i$ when $i < 2$, and $X_i = 0$ for $i \ge 2$. Then
for almost every $\omega$ the partial sums $X_0 + \dots + X_{n-1}$ tend to $X_0 + X_1$ as
$n \to \infty$. -/
theorem series_that_stops :
    ∀ᵐ ω ∂coins, Tendsto (fun n => ∑ i ∈ range n,
      (fun i (ω : ℕ → Bool) => if i < 2 then sgn (ω i) else 0) i ω) atTop
      (𝓝 (sgn (ω 0) + sgn (ω 1))) := by
  have hX : ∀ i, Measurable fun ω : ℕ → Bool => if i < 2 then sgn (ω i) else 0 := fun i =>
    (measurable_of_finite (fun b : Bool => if i < 2 then sgn b else 0)).comp
      (measurable_pi_apply i)
  have hind : iIndepFun (fun i (ω : ℕ → Bool) => if i < 2 then sgn (ω i) else 0) coins :=
    iIndepFun_coins fun i b => if i < 2 then sgn b else 0
  have hstop : ∀ n, 2 ≤ n → ∀ ω : ℕ → Bool,
      ∑ i ∈ range n, (if i < 2 then sgn (ω i) else 0) = sgn (ω 0) + sgn (ω 1) := by
    intro n hn ω
    induction n, hn using Nat.le_induction with
    | base => simp [sum_range_succ]
    | succ n hn ih =>
      rw [sum_range_succ, ih, ite_eq_right (by omega), add_zero]
  have hin : TendstoInMeasure coins (fun n ω => ∑ i ∈ range n,
      (fun i (ω : ℕ → Bool) => if i < 2 then sgn (ω i) else 0) i ω) atTop
      (fun ω => sgn (ω 0) + sgn (ω 1)) := fun ε hε => by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn => ?_
    have hset : {ω : ℕ → Bool | ε ≤ edist (∑ i ∈ range n,
        (fun i (ω : ℕ → Bool) => if i < 2 then sgn (ω i) else 0) i ω)
        (sgn (ω 0) + sgn (ω 1))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hstop n hn ω, edist_self]
      exact hε
    rw [hset, measure_empty]
  exact ae_tendsto_of_tendstoInMeasure hX hind hin

end MathlibExtTest.Probability.OttavianiInequality
