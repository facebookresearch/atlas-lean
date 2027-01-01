/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ETC.Regret

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explore-then-commit without knowledge of the gaps

The regret bound of explore-then-commit, `regret_etc_le`, charges each arm of gap `Δ` at most
`Δ exp (-m Δ² / 4)` per commitment round. Over all gaps `Δ`, this is at most `√(2 / (e m))`,
attained at `Δ = √(2 / m)`. So for every exploration parameter `m ≥ 1`, explore-then-commit has
regret at most `m ∑_i Δ_i + (n - m k) (k - 1) √(2 / (e m))`, whatever the gaps. With
`m = ⌈n^(2/3)⌉` the second term is at most `√(2 / e) (k - 1) n^(2/3)`, and when the gaps are at
most `1` the regret is at most `(1 + √(2 / e)) (k - 1) n^(2/3) + (k - 1)`.

## Main statements

* `regret_etc_le_gap_free`: the bound for every `m ≥ 1`.
* `regret_etc_ceil_rpow_le`: the bounds for `m = ⌈n^(2/3)⌉`.

## Implementation notes

The bound on `Δ exp (-m Δ² / 4)` is `u exp (-u) ≤ exp (-1)` for `u = m Δ² / 2`, which is
`u ≤ exp (u - 1)`. The arm of largest mean has gap `0`, so only `k - 1` arms contribute. The
explore-then-commit policy, the bandit model and the regret are those of the modules on
explore-then-commit; `e` is `Real.exp 1` and `n^(2/3)` is `(n : ℝ) ^ ((2 : ℝ) / 3)`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020
  (not read; unverified), as background for explore-then-commit.
-/

@[expose] public section

open Finset Real ProbabilityTheory Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.ETC

variable {k : ℕ}

/-! ### The largest charge of one arm -/

-- `Δ exp (-m Δ² / 4) ≤ √(2 / (e m))` for every real `Δ` and every `m > 0`.
theorem mul_exp_neg_mul_sq_le {m : ℝ} (hm : 0 < m) (Δ : ℝ) :
    Δ * exp (-m * Δ ^ 2 / 4) ≤ √(2 / (exp 1 * m)) := by
  rcases lt_or_ge Δ 0 with hΔ | hΔ
  · exact (mul_neg_of_neg_of_pos hΔ (exp_pos _)).le.trans (sqrt_nonneg _)
  refine le_sqrt_of_sq_le ?_
  set u := m * Δ ^ 2 / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  -- `u ≤ exp (u - 1)`, so `u exp (-u) ≤ exp (-1)`.
  have h1 : u * exp (-u) ≤ exp (-1) := by
    have h := add_one_le_exp (u - 1)
    have h2 : u * exp (-u) ≤ exp (u - 1) * exp (-u) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    rwa [← exp_add, show u - 1 + -u = -1 by ring] at h2
  have hsq : (Δ * exp (-m * Δ ^ 2 / 4)) ^ 2 = 2 / m * (u * exp (-u)) := by
    rw [mul_pow, ← exp_nat_mul, hu]
    field_simp
    ring_nf
  rw [hsq]
  calc 2 / m * (u * exp (-u)) ≤ 2 / m * exp (-1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 / (exp 1 * m) := by
      rw [exp_neg]
      field_simp

-- A sum over `k ≥ 1` arms of terms at most `c`, one of which is `0`, is at most `(k - 1) c`.
private theorem sum_le_sub_one_mul [NeZero k] {f : Fin k → ℝ} {c : ℝ} {i₀ : Fin k}
    (h0 : f i₀ = 0) (hc : ∀ i, f i ≤ c) : ∑ i, f i ≤ ((k : ℝ) - 1) * c := by
  rw [← add_sum_erase _ _ (mem_univ i₀), h0, zero_add]
  calc ∑ i ∈ univ.erase i₀, f i ≤ ∑ _i ∈ univ.erase i₀, c := sum_le_sum fun i _ => hc i
    _ = ((k : ℝ) - 1) * c := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)), Nat.cast_one]

-- The commitment charges of all arms add up to at most `(k - 1) √(2 / (e m))`.
theorem sum_gap_mul_exp_le [NeZero k] (ν : StochasticBandit k) {m : ℝ} (hm : 0 < m) :
    ∑ i, (ν.maxMean - ν.mean i) * exp (-m * (ν.maxMean - ν.mean i) ^ 2 / 4) ≤
      ((k : ℝ) - 1) * √(2 / (exp 1 * m)) := by
  obtain ⟨i₀, hi₀⟩ := ν.exists_mean_eq_maxMean
  exact sum_le_sub_one_mul (i₀ := i₀) (by rw [hi₀, sub_self, zero_mul])
    fun i => mul_exp_neg_mul_sq_le hm _

/-! ### Regret bounds that do not depend on the gaps -/

/-- **Regret of explore-then-commit without knowledge of the gaps.** Let $\nu = (P_1, \dots, P_k)$
be a stochastic $k$-armed bandit, $k \ge 1$, whose reward laws are $1$-subgaussian: for every arm
$i$, the centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the mean of arm $i$, has a
sub-Gaussian moment-generating function with parameter $1$ under $P_i$. Let $\mu^* = \max_i \mu_i$
be the largest mean and $\Delta_i = \mu^* - \mu_i$ the suboptimality gap of arm $i$. For all
integers $m \ge 1$ and $n \ge mk$, the regret $R_n$ over $n$ rounds of explore-then-commit with
parameter $m$, which plays each arm $m$ times and then commits to the arm of largest empirical mean
in these rounds (the least such arm in case of ties), satisfies

$$R_n \le m \sum_{i=1}^{k} \Delta_i + (n - mk)\,(k - 1) \sqrt{\frac{2}{e\, m}},$$

where $e$ is Euler's number. The second term does not depend on the gaps.

Source: derived here. Background for explore-then-commit: T. Lattimore and Cs. Szepesvári,
*Bandit Algorithms*, Cambridge University Press, 2020 (not read; unverified). -/
theorem regret_etc_le_gap_free [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {m n : ℕ} (hm : 1 ≤ m)
    (hn : m * k ≤ n) :
    regret ν (etc m) n ≤ m * ∑ i, (ν.maxMean - ν.mean i) +
      ((n : ℝ) - m * k) * (((k : ℝ) - 1) * √(2 / (exp 1 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnk : (0 : ℝ) ≤ (n : ℝ) - m * k := by
    rw [sub_nonneg]
    exact_mod_cast hn
  refine (regret_etc_le hν hn).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (sum_gap_mul_exp_le ν hm') hnk

-- `n √(2 / (e m)) ≤ √(2 / e) n^(2/3)` when `n^(2/3) ≤ m` and `n ≥ 1`.
private theorem mul_sqrt_le_rpow {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ m) :
    (n : ℝ) * √(2 / (exp 1 * m)) ≤ √(2 / exp 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) with ht
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < t := rpow_pos_of_pos (by linarith) _
  have ht2 : (n : ℝ) ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [ht, ← rpow_natCast, ← rpow_mul hn0]
    norm_num
  have ht3 : (n : ℝ) = t ^ 3 := by
    rw [ht, ← rpow_natCast, ← rpow_mul hn0]
    norm_num
  rw [ht2] at hm ⊢
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  calc (n : ℝ) * √(2 / (exp 1 * m)) ≤ (n : ℝ) * √(2 / (exp 1 * t ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hn0
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hm (exp_pos 1).le)
    _ = √(2 / exp 1) * t ^ 2 := by
        rw [div_mul_eq_div_div, sqrt_div' _ (sq_nonneg t), sqrt_sq ht0.le, ht3]
        field_simp

/-- **Regret of explore-then-commit with $\lceil n^{2/3} \rceil$ exploration rounds per arm.** Let
$\nu = (P_1, \dots, P_k)$ be a stochastic $k$-armed bandit, $k \ge 1$, whose reward laws are
$1$-subgaussian: for every arm $i$, the centred reward $x \mapsto x - \mu_i$, where $\mu_i$ is the
mean of arm $i$, has a sub-Gaussian moment-generating function with parameter $1$ under $P_i$. Let
$\mu^* = \max_i \mu_i$ be the largest mean and $\Delta_i = \mu^* - \mu_i$ the suboptimality gap of
arm $i$. For an integer $n \ge 0$, let $m = \lceil n^{2/3} \rceil$ be the least natural number at
least $n^{2/3}$, and suppose that $mk \le n$. Then the regret $R_n$ over $n$ rounds of
explore-then-commit with parameter $m$, which plays each arm $m$ times and then commits to the arm
of largest empirical mean in these rounds (the least such arm in case of ties), satisfies

$$R_n \le \lceil n^{2/3} \rceil \sum_{i=1}^{k} \Delta_i + \sqrt{\frac{2}{e}}\,(k - 1)\, n^{2/3},$$

where $e$ is Euler's number, and if moreover $\Delta_i \le 1$ for every arm $i$, then

$$R_n \le \Bigl(1 + \sqrt{\frac{2}{e}}\Bigr)(k - 1)\, n^{2/3} + k - 1.$$

Source: derived here. Background for explore-then-commit: T. Lattimore and Cs. Szepesvári,
*Bandit Algorithms*, Cambridge University Press, 2020 (not read; unverified). -/
theorem regret_etc_ceil_rpow_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {n : ℕ}
    (hn : ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ * k ≤ n) :
    regret ν (etc ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) n ≤
        ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ * ∑ i, (ν.maxMean - ν.mean i) +
          √(2 / exp 1) * ((k : ℝ) - 1) * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      ((∀ i, ν.maxMean - ν.mean i ≤ 1) →
        regret ν (etc ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) n ≤
          (1 + √(2 / exp 1)) * ((k : ℝ) - 1) * (n : ℝ) ^ ((2 : ℝ) / 3) + ((k : ℝ) - 1)) := by
  set m := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ with hm_def
  have hk : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    rw [sub_nonneg]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hgap : ∀ i, 0 ≤ ν.maxMean - ν.mean i := fun i => sub_nonneg.2 (ν.mean_le_maxMean i)
  have hS0 : 0 ≤ ∑ i, (ν.maxMean - ν.mean i) := sum_nonneg fun i _ => hgap i
  have hc : 0 ≤ √(2 / exp 1) := sqrt_nonneg _
  have hp0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := rpow_nonneg (Nat.cast_nonneg n) _
  -- The first bound.
  have first : regret ν (etc m) n ≤
      m * ∑ i, (ν.maxMean - ν.mean i) + √(2 / exp 1) * ((k : ℝ) - 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have hm0 : m = 0 := by
        rw [hm_def, Nat.cast_zero, zero_rpow (by norm_num), Nat.ceil_zero]
      have h := regret_etc_le hν hn
      rw [hm0] at h ⊢
      simp only [zero_mul, sub_zero, zero_add, CharP.cast_eq_zero, zero_rpow
        (show (2 : ℝ) / 3 ≠ 0 by norm_num), mul_zero] at h ⊢
      exact h
    · have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
      have hmle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ m := Nat.le_ceil _
      refine (regret_etc_le_gap_free hν hm1 hn).trans (add_le_add le_rfl ?_)
      have hnk : (n : ℝ) - m * k ≤ n := by
        have : (0 : ℝ) ≤ m * k := by positivity
        linarith
      have hnk0 : (0 : ℝ) ≤ (n : ℝ) - m * k := by
        rw [sub_nonneg]
        exact_mod_cast hn
      calc ((n : ℝ) - m * k) * (((k : ℝ) - 1) * √(2 / (exp 1 * m)))
          ≤ (n : ℝ) * (((k : ℝ) - 1) * √(2 / (exp 1 * m))) :=
            mul_le_mul_of_nonneg_right hnk (mul_nonneg hk (sqrt_nonneg _))
        _ = ((k : ℝ) - 1) * ((n : ℝ) * √(2 / (exp 1 * m))) := by ring
        _ ≤ ((k : ℝ) - 1) * (√(2 / exp 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (mul_sqrt_le_rpow hn1 hmle) hk
        _ = √(2 / exp 1) * ((k : ℝ) - 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
  refine ⟨first, fun h1 => first.trans ?_⟩
  -- The second bound: `∑ Δ_i ≤ k - 1` and `m ≤ n^(2/3) + 1`.
  obtain ⟨i₀, hi₀⟩ := ν.exists_mean_eq_maxMean
  have hS : ∑ i, (ν.maxMean - ν.mean i) ≤ ((k : ℝ) - 1) * 1 :=
    sum_le_sub_one_mul (i₀ := i₀) (by rw [hi₀, sub_self]) h1
  have hmlt : (m : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := (Nat.ceil_lt_add_one hp0).le
  have hmS : (m : ℝ) * ∑ i, (ν.maxMean - ν.mean i) ≤
      ((n : ℝ) ^ ((2 : ℝ) / 3) + 1) * ((k : ℝ) - 1) := by
    rw [mul_one] at hS
    exact mul_le_mul hmlt hS hS0 (by positivity)
  nlinarith [hmS]

end Cslib.MachineLearning.ETC
