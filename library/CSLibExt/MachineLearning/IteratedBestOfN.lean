/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BestOfN

/-!
# Iterated best-of-n

Best-of-`n` sampling draws `n` answers from a law `μ` on a finite set `Y` with a total order and
keeps the one of largest reward `r`, ties broken by the order of `Y` (`bestOfN`). A model can be
trained to imitate this rule, and the same can be done again from the new model. This module
computes what exact rounds give: each round assumes that the new model has exactly the law of
best-of-`n` of the previous one.

* `bestOfN_bestOfN` (for `n, k ≥ 1`): best-of-`1` is `μ`, best-of-`k` of best-of-`n` is
  best-of-`k n`, so `m` exact rounds of best-of-`n` give best-of-`n^m`: `m` rounds with `n` draws
  per prompt do what one round with `n^m` draws does. The Kullback–Leibler divergence of `m` rounds
  from `μ` is at most `m log n - (n^m - 1)/n^m`, so it grows at most linearly in the number of
  rounds.
* `failure_iterate_bestOfN` (for `n ≥ 1`, and `y` the highest-ranked answer of positive
  probability, with `p = μ(y) > 0`): after `m` rounds another answer than `y` has probability
  `(1 - p)^(n^m)`, so for `n ≥ 2` the failure probability decreases doubly exponentially in the
  number of rounds; it is at most `η > 0` as soon as `n^m ≥ log(1/η)/p`.

The errors of the training are not treated.

## Proof outline

* The distribution function of the rank under best-of-`n` is the `n`-th power of that under `μ`:
  summing `F(y')^n - F⁻(y')^n` over the answers ranked at most `y` telescopes to `F(y)^n`. With
  the law `F(y)^k - F⁻(y)^k` of best-of-`k` (`toReal_bestOfN`), best-of-`k` of best-of-`n` puts
  `F(y)^(kn) - F⁻(y)^(kn)` on `y`. The rounds follow by induction, and the divergence bound is
  `klDiv_bestOfN_le` for `n^m` draws.
* At the highest-ranked answer `y` of positive probability, `F(y) = 1` and `F⁻(y) = 1 - p`, and
  `(1 - p)^N ≤ e^(-pN)`.

## References

* P. G. Sessa et al., *BOND: Aligning LLMs with Best-of-N Distillation*, 2024 (not read;
  unverified)
* [N. Stiennon, L. Ouyang, J. Wu, D. M. Ziegler, R. Lowe, C. Voss, A. Radford, D. Amodei and
  P. Christiano, *Learning to Summarize from Human Feedback*][stiennon2020learning] (not read;
  unverified), as background for best-of-`n` sampling.
-/

@[expose] public section

open Finset MeasureTheory InformationTheory Cslib.MachineLearning.BestOfN

namespace Cslib.MachineLearning.IteratedBestOfN

variable {Y : Type*} [LinearOrder Y] [Fintype Y]

/-! ### The distribution function of best-of-n -/

omit [Fintype Y] in
-- Summing a difference over the answers, ordered by rank, telescopes.
private theorem sum_sub_telescope (r : Y → ℝ) (p : Y → ℝ) (H : ℝ → ℝ) (s : Finset Y) :
    ∑ y ∈ s, (H (∑ y' ∈ s with rank r y' ≤ rank r y, p y') -
        H (∑ y' ∈ s with rank r y' < rank r y, p y')) = H (∑ y ∈ s, p y) - H 0 := by
  induction s using Finset.induction_on_max_value (rank r) with
  | empty => simp
  | insert a s has hmax ih =>
    have hlt : ∀ x ∈ s, rank r x < rank r a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) fun h => has (rank_injective r h ▸ hx)
    have e1 : ∀ y ∈ s, ∑ y' ∈ insert a s with rank r y' ≤ rank r y, p y' =
        ∑ y' ∈ s with rank r y' ≤ rank r y, p y' := fun y hy => by
      rw [filter_insert, ite_eq_right (not_le.2 (hlt y hy))]
    have e2 : ∀ y ∈ s, ∑ y' ∈ insert a s with rank r y' < rank r y, p y' =
        ∑ y' ∈ s with rank r y' < rank r y, p y' := fun y hy => by
      rw [filter_insert, ite_eq_right (not_lt.2 (hlt y hy).le)]
    have e3 : ∑ y' ∈ insert a s with rank r y' ≤ rank r a, p y' = p a + ∑ y ∈ s, p y := by
      rw [filter_insert, ite_eq_left le_rfl, sum_insert (by simp [has]),
        filter_true_of_mem fun x hx => hmax x hx]
    have e4 : ∑ y' ∈ insert a s with rank r y' < rank r a, p y' = ∑ y ∈ s, p y := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem fun x hx => hlt x hx]
    have hs : ∑ y ∈ s, (H (∑ y' ∈ insert a s with rank r y' ≤ rank r y, p y') -
        H (∑ y' ∈ insert a s with rank r y' < rank r y, p y')) =
        ∑ y ∈ s, (H (∑ y' ∈ s with rank r y' ≤ rank r y, p y') -
          H (∑ y' ∈ s with rank r y' < rank r y, p y')) :=
      sum_congr rfl fun y hy => by rw [e1 y hy, e2 y hy]
    rw [sum_insert has, hs, ih, e3, e4, sum_insert has]
    ring

-- The distribution function of the rank under best-of-`n` is the `n`-th power of that under `μ`.
private theorem cdf_bestOfN (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] (y : Y) :
    cdf (bestOfN μ r n) r y = cdf μ r y ^ n := by
  set s : Finset Y := univ.filter fun y' ↦ rank r y' ≤ rank r y
  have h1 : ∀ y' ∈ s, ∑ y'' ∈ s with rank r y'' ≤ rank r y', (μ y'').toReal = cdf μ r y' :=
    fun y' hy' ↦ by
      have hy'' : rank r y' ≤ rank r y := (mem_filter.1 hy').2
      rw [cdf, filter_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hy'', h⟩⟩
  have h2 : ∀ y' ∈ s, ∑ y'' ∈ s with rank r y'' < rank r y', (μ y'').toReal = cdfBelow μ r y' :=
    fun y' hy' ↦ by
      have hy'' : rank r y' ≤ rank r y := (mem_filter.1 hy').2
      rw [cdfBelow, filter_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le.trans hy'', h⟩⟩
  have ht := sum_sub_telescope r (fun y ↦ (μ y).toReal) (fun u ↦ u ^ n) s
  rw [sum_congr rfl fun y' hy' ↦ by rw [h1 y' hy', h2 y' hy']] at ht
  rw [cdf, sum_congr rfl fun y' _ ↦ toReal_bestOfN μ r y', ht, zero_pow (NeZero.ne n), sub_zero]
  rfl

-- The strict distribution function of the rank under best-of-`n` is the `n`-th power of that
-- under `μ`.
private theorem cdfBelow_bestOfN (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] (y : Y) :
    cdfBelow (bestOfN μ r n) r y = cdfBelow μ r y ^ n := by
  have h := cdf_eq_cdfBelow_add (bestOfN μ r n) r y
  rw [cdf_bestOfN, toReal_bestOfN] at h
  linarith

omit [LinearOrder Y] [Fintype Y] in
-- Two laws with the same real masses are equal.
private theorem PMF.ext_toReal {ν ν' : PMF Y} (h : ∀ y, (ν y).toReal = (ν' y).toReal) :
    ν = ν' :=
  PMF.ext fun y ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (h y)

-- Best-of-`k` of best-of-`n` is best-of-`k n`.
private theorem bestOfN_comp (μ : PMF Y) (r : Y → ℝ) {n k : ℕ} [NeZero n] [NeZero k] :
    bestOfN (bestOfN μ r n) r k = bestOfN μ r (k * n) :=
  PMF.ext_toReal fun y ↦ by
    rw [toReal_bestOfN, toReal_bestOfN, cdf_bestOfN, cdfBelow_bestOfN, ← pow_mul, ← pow_mul,
      mul_comm n k]

-- `m` rounds of best-of-`n` are best-of-`n ^ m`.
private theorem iterate_bestOfN (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] (m : ℕ) :
    (fun ν ↦ bestOfN ν r n)^[m] μ = bestOfN μ r (n ^ m) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero, id]
    refine (PMF.ext_toReal fun y ↦ ?_)
    rw [toReal_bestOfN, pow_zero, pow_one, pow_one, cdf_eq_cdfBelow_add]
    ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, bestOfN_comp]
    exact PMF.ext_toReal fun y ↦ by rw [toReal_bestOfN, toReal_bestOfN, pow_succ, mul_comm]

/-- **Exact rounds of best-of-n compose.** Let $Y$ be a finite set with a total order $\le$ and a
σ-algebra in which every singleton is measurable, $\mu$ a probability mass function on $Y$ and $r$
a real reward on $Y$. Rank answers by reward, ties broken by $\le$: $y$ is ranked below $y'$ when
$r(y) < r(y')$, or $r(y) = r(y')$ and $y < y'$. For $n \ge 1$ let $B_n(\mu)$ be the best-of-$n$
law, the law of the highest-ranked of $n$ independent draws from $\mu$, and let $B_n^m(\mu)$ be
$m$ exact rounds of it ($B_n^0(\mu) = \mu$, $B_n^{m+1}(\mu) = B_n(B_n^m(\mu))$). Then, for
$n, k \ge 1$:

1. $B_1(\mu) = \mu$;
2. $B_k(B_n(\mu)) = B_{kn}(\mu)$;
3. $B_n^m(\mu) = B_{n^m}(\mu)$ for every $m$;
4. the Kullback–Leibler divergence of $B_n^m(\mu)$ from $\mu$ is at most
   $m \log n - (n^m - 1)/n^m$ for every $m$, where $\log$ is the natural logarithm.

So $m$ exact rounds of best-of-$n$ give best-of-$n^m$: $m$ rounds with $n$ draws per prompt do
what one round with $n^m$ draws does, and the divergence from the start grows at most linearly in
the number of rounds.

Source: derived here. Background: P. G. Sessa et al., *BOND: Aligning LLMs with Best-of-N
Distillation*, 2024 (not read; unverified); [N. Stiennon, L. Ouyang, J. Wu, D. M. Ziegler,
R. Lowe, C. Voss, A. Radford, D. Amodei and P. Christiano, *Learning to Summarize from Human
Feedback*][stiennon2020learning] (not read; unverified). -/
theorem bestOfN_bestOfN [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : PMF Y) (r : Y → ℝ)
    {n k : ℕ} [NeZero n] [NeZero k] :
    bestOfN μ r 1 = μ ∧
    bestOfN (bestOfN μ r n) r k = bestOfN μ r (k * n) ∧
    (∀ m, (fun ν ↦ bestOfN ν r n)^[m] μ = bestOfN μ r (n ^ m)) ∧
    ∀ m, klDiv ((fun ν ↦ bestOfN ν r n)^[m] μ).toMeasure μ.toMeasure ≤
      ENNReal.ofReal (m * Real.log n - ((n : ℝ) ^ m - 1) / (n : ℝ) ^ m) := by
  refine ⟨PMF.ext_toReal fun y ↦ ?_, bestOfN_comp μ r, iterate_bestOfN μ r, fun m ↦ ?_⟩
  · rw [toReal_bestOfN, pow_one, pow_one, cdf_eq_cdfBelow_add]
    ring
  rw [iterate_bestOfN μ r m]
  have h := klDiv_bestOfN_le μ r (n := n ^ m)
  simpa only [Nat.cast_pow, Real.log_pow] using h

/-- **After m rounds of best-of-n, the best answer is missed with probability (1 − p)^(n^m).** Let
$Y$ be a finite set with a total order $\le$, $\mu$ a probability mass function on $Y$ and $r$ a
real reward on $Y$; rank answers by reward, ties broken by $\le$. For $n \ge 1$ let
$B_n^m(\mu)$ be $m$ exact rounds of best-of-$n$: $B_n^0(\mu) = \mu$, and each round replaces the
law by that of the highest-ranked of $n$ independent draws from it. Let $y$ be the highest-ranked
answer of positive probability: $\mu(y) > 0$, and every answer $y'$ with $\mu(y') > 0$ is ranked
at most $y$; let $p = \mu(y)$. Then, for every $m$:

1. the probability $1 - B_n^m(\mu)(y)$ of another answer than $y$ is $(1 - p)^{n^m}$;
2. for every $\eta > 0$, if $n^m \ge \log(1/\eta)/p$ this probability is at most $\eta$.

So for $n \ge 2$ the failure probability decreases doubly exponentially in the number of rounds.

Source: derived here. Background: P. G. Sessa et al., *BOND: Aligning LLMs with Best-of-N
Distillation*, 2024 (not read; unverified); [N. Stiennon, L. Ouyang, J. Wu, D. M. Ziegler,
R. Lowe, C. Voss, A. Radford, D. Amodei and P. Christiano, *Learning to Summarize from Human
Feedback*][stiennon2020learning] (not read; unverified). -/
theorem failure_iterate_bestOfN (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] {y : Y}
    (hy : μ y ≠ 0) (htop : ∀ y', μ y' ≠ 0 → rank r y' ≤ rank r y) (m : ℕ) :
    1 - (((fun ν ↦ bestOfN ν r n)^[m] μ) y).toReal = (1 - (μ y).toReal) ^ (n ^ m) ∧
    ∀ η : ℝ, 0 < η → Real.log (1 / η) / (μ y).toReal ≤ (n : ℝ) ^ m →
      1 - (((fun ν ↦ bestOfN ν r n)^[m] μ) y).toReal ≤ η := by
  rw [iterate_bestOfN μ r m]
  set p := (μ y).toReal
  have hp0 : 0 < p := ENNReal.toReal_pos hy (PMF.apply_ne_top _ _)
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using PMF.coe_le_one μ y)
  -- the distribution functions at the top answer
  have hF : cdf μ r y = 1 := by
    have hsum : ∑ y', (μ y').toReal = 1 := by
      rw [← ENNReal.toReal_sum fun y' _ ↦ PMF.apply_ne_top μ y']
      simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal μ.tsum_coe
    rw [cdf, ← hsum, sum_filter]
    refine sum_congr rfl fun y' _ ↦ ?_
    split_ifs with h
    · rfl
    · by_contra hne
      have : μ y' ≠ 0 := fun h0 ↦ hne (by rw [h0, ENNReal.toReal_zero])
      exact h (htop y' this)
  have hF' : cdfBelow μ r y = 1 - p := by
    have := cdf_eq_cdfBelow_add μ r y
    rw [hF] at this
    linarith
  have hfail : 1 - (bestOfN μ r (n ^ m) y).toReal = (1 - p) ^ (n ^ m) := by
    rw [toReal_bestOfN, hF, hF', one_pow]
    ring
  refine ⟨hfail, fun η hη h ↦ ?_⟩
  rw [hfail]
  have hq0 : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ (n ^ m) ≤ Real.exp (-p) ^ (n ^ m) := by
        refine pow_le_pow_left₀ hq0 ?_ _
        linarith [Real.add_one_le_exp (-p)]
    _ = Real.exp (-(p * (n : ℝ) ^ m)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
    _ ≤ Real.exp (-Real.log (1 / η)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rwa [div_le_iff₀ hp0, mul_comm] at h
    _ = η := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη]

end Cslib.MachineLearning.IteratedBestOfN
