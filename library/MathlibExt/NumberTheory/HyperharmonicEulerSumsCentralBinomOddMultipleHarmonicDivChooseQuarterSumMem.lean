/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSums.BetaPeriods

/-!
# Reciprocal-binomial weighted odd harmonic sums at one quarter

The sums of order `1 / 2` at the shift `1 / 4` without a binomial weight follow from the beta and
polygamma values in `MathlibExt.NumberTheory.HyperharmonicEulerSums.BetaPeriods`. A recurrence
introduces the reciprocal binomial coefficient, and a telescoping identity supplies the rational
boundary term when the power in the denominator drops to zero.
-/

namespace MetaMathlibExt

namespace QuarterBinomial

open Complex Finset Filter
open scoped Topology

noncomputable section

local notation "𝓑" => eulerSumBetaPeriodAlgebra

private def period : ℂ := ((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹ : ℝ) : ℂ)

private lemma avoid_poles {a : ℂ} (ha : 0 < a.re) (n : ℕ) : a ≠ -(n : ℂ) := by
  rintro rfl
  simp only [neg_re, natCast_re] at ha
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma rat_coeff (q : ℚ) : (q : ℂ) ∈ 𝓑 := eulerSumBetaPeriodAlgebra.algebraMap_mem q

private lemma quarter_pos : 0 < (1 / 4 : ℂ).re := by norm_num

private lemma half_pos : 0 < (1 / 2 : ℂ).re := by norm_num

private lemma three_pos : 0 < (3 / 4 : ℂ).re := by norm_num

-- The same first-order binomial recurrence controls both boundaries of the
-- (weight, exponent) grid. Here `weight k m` has no quarter-shift denominator.
private def weight (k m n : ℕ) :=
  generalizedHyperharmonic n k (1 / 2) / ((n + m).choose m : ℂ)

private lemma weight_step (k m n : ℕ) :
    (n + (m + 1) : ℂ) * weight k (m + 1) n = (m + 1 : ℂ) * weight k m n := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq (n + m) m)
  simp only [Nat.add_assoc, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have hn (i : ℕ) : ((n + i).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  unfold weight
  field_simp [hn]
  linear_combination generalizedHyperharmonic n k (1 / 2) * h

private lemma weight_bound (k m n : ℕ) :
    ‖weight k m n‖ ≤ ‖generalizedHyperharmonic n k (1 / 2)‖ := by
  rw [weight, norm_div, norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.choose_pos (by omega : m ≤ n + m))

private lemma weight_summable (k m : ℕ) : Summable (weight k (m + 1)) := by
  have hs := (hyperharmonicEulerSum_duality k 0 (1 / 2) (1 - (m + 1)) (by norm_num)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k])).1
  simp only [sub_sub_cancel, Nat.cast_zero, zero_add, zpow_one] at hs
  have h := (summable_nat_add_iff k (f := fun n : ℕ =>
    generalizedHyperharmonic n k (1 / 2) / (n + (m + 1) : ℂ))).mp hs
  refine (h.mul_left (m + 1 : ℂ)).norm.of_norm_bounded fun n => ?_
  have hn : (n + (m + 1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + (m + 1) ≠ 0)
  rw [← mul_div_cancel_left₀ (weight k (m + 1) n) hn, weight_step, norm_div, norm_mul,
    norm_mul, norm_div, ← mul_div_assoc]
  gcongr
  exact weight_bound k m n

private lemma telescope (k m n : ℕ) :
    (m + 1 / 2 : ℂ) * weight k (m + 1) n -
      (if k = 0 then 0 else weight (k - 1) (m + 1) n) =
      (m + 1 : ℂ) * (weight k m n - weight k m (n + 1)) := by
  have hc := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq (n + (m + 1)) m)
  rw [show n + (m + 1) - m = n + 1 by omega, show n + (m + 1) = n + 1 + m by omega] at hc
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  have hnext : (m + 1 : ℂ) * weight k m (n + 1) =
      (n + 1 : ℂ) * generalizedHyperharmonic (n + 1) k (1 / 2) /
        ((n + (m + 1)).choose (m + 1) : ℂ) := by
    have hn (i : ℕ) (hi : i ≤ n + 1 + m) : ((n + 1 + m).choose i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hi)
    rw [weight, show n + (m + 1) = n + 1 + m by omega]
    field_simp [hn _ (by omega : m ≤ n + 1 + m), hn _ (by omega : m + 1 ≤ n + 1 + m)]
    linear_combination generalizedHyperharmonic (n + 1) k (1 / 2) * hc
  rw [mul_sub, ← weight_step, hnext, generalizedHyperharmonic_succ]
  unfold weight
  split <;> ring

private lemma weight_rational (k m : ℕ) : ∃ q : ℚ, HasSum (weight k (m + 1)) (q : ℂ) := by
  have step (k : ℕ) (q : ℚ) (hq : HasSum (fun n => if k = 0 then 0 else
      weight (k - 1) (m + 1) n) (q : ℂ)) : ∃ r : ℚ, HasSum (weight k (m + 1)) (r : ℂ) := by
    have hw := (weight_summable k m).hasSum
    have hs := ((hw.mul_left (m + 1 / 2 : ℂ)).sub hq).tendsto_sum_nat
    simp_rw [telescope, ← Finset.mul_sum, sum_range_sub'] at hs
    have hz : Tendsto (weight k m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (weight_bound k m)
        (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_generalizedHyperharmonic (1 / 2) k (by norm_num)))
    have he := tendsto_nhds_unique hs ((tendsto_const_nhds.sub hz).const_mul (m + 1 : ℂ))
    have hinit : weight k m 0 = ((if k = 0 then 1 else 0 : ℚ) : ℂ) := by
      by_cases hk : k = 0
      · simp [weight, hk, generalizedHyperharmonic_zero_zero]
      · simp [weight, hk, generalizedHyperharmonic_of_lt (show 0 < k by omega)]
    rw [sub_zero, hinit] at he
    refine ⟨((m + 1) * (if k = 0 then 1 else 0) + q) / (m + 1 / 2), ?_⟩
    have hm : (m + 1 / 2 : ℂ) ≠ 0 := fun h => avoid_poles half_pos m (eq_neg_of_add_eq_zero_right h)
    apply (weight_summable k m).hasSum_iff.mpr
    push_cast at he ⊢
    rw [eq_div_iff hm, mul_comm]
    exact sub_eq_iff_eq_add.mp he
  induction k with
  | zero => exact step 0 0 (by simp)
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact step (k + 1) q (by simpa using hq)

private def term (k m p n : ℕ) := weight k m n / (n + 1 / 4 : ℂ) ^ p

private def Evaluated (k m p : ℕ) : Prop :=
  ∃ q : ℚ, ∃ x ∈ 𝓑, HasSum (term k m p) (q + period * x)

private lemma unweighted (k j : ℕ) : Evaluated k 0 (j + 1) := by
  obtain ⟨x, hx, h⟩ := exists_hasSum_generalizedHyperharmonic_eq_beta_mul
    eulerSumBetaPeriodAlgebra (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun n _ hz => polygamma_quarters_mem_eulerSumBetaPeriodAlgebra n
      (by norm_num at hz ⊢; tauto)) k j
  rw [beta_quarters_eq_lemniscate.1, Complex.ofReal_mul, mul_comm (Complex.ofReal 2),
    mul_assoc] at h
  refine ⟨0, ((2 : ℝ) : ℂ) * x, mul_mem (by simp) hx, ?_⟩
  rw [Rat.cast_zero, zero_add]
  exact h.congr_fun fun n => by
    rw [show (1 - ((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num]
    simp [term, weight]

-- Subtract the term one step below from the term one step to the left.
private lemma term_step (k m p n : ℕ) :
    term k (m + 1) (p + 1) n =
      ((m + 1 : ℂ) * term k m (p + 1) n - term k (m + 1) p n) / (m + 3 / 4 : ℂ) := by
  have hm : (m + 3 / 4 : ℂ) ≠ 0 := fun h =>
    avoid_poles three_pos m (eq_neg_of_add_eq_zero_right h)
  have hn : (n + 1 / 4 : ℂ) ≠ 0 := fun h =>
    avoid_poles quarter_pos n (eq_neg_of_add_eq_zero_right h)
  unfold term
  rw [eq_div_iff hm, div_mul_eq_mul_div, ← mul_div_assoc, ← weight_step,
    ← mul_div_mul_right (weight k (m + 1) n) ((n + 1 / 4 : ℂ) ^ p) hn,
    ← pow_succ, ← sub_div]
  congr 1
  ring

private lemma Evaluated.step {k m p : ℕ} (h₁ : Evaluated k m (p + 1))
    (h₂ : Evaluated k (m + 1) p) : Evaluated k (m + 1) (p + 1) := by
  obtain ⟨q, x, hx, hs⟩ := h₁
  obtain ⟨r, y, hy, ht⟩ := h₂
  refine ⟨((m + 1) * q - r) / (m + 3 / 4), ((m + 1 : ℂ) * x - y) * (m + 3 / 4 : ℂ)⁻¹,
    mul_mem (sub_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _)) hx) hy)
      (by simpa using rat_coeff (m + 3 / 4)⁻¹), ?_⟩
  have h := ((hs.mul_left (m + 1 : ℂ)).sub ht).div_const (m + 3 / 4 : ℂ)
  convert h.congr_fun (term_step k m p) using 1
  push_cast
  ring

private lemma weighted (k m j : ℕ) : Evaluated k m (j + 1) := by
  induction m generalizing j with
  | zero => exact unweighted k j
  | succ m ih =>
    induction j with
    | zero =>
      obtain ⟨q, hq⟩ := weight_rational k m
      apply (ih 0).step
      refine ⟨q, 0, zero_mem _, ?_⟩
      rw [mul_zero, add_zero]
      exact hq.congr_fun fun n => by simp [term]
    | succ j hj => exact (ih (j + 1)).step hj

end

end QuarterBinomial

open QuarterBinomial

/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ at the shift $1/4$.** Let $O_n(k)$
denote the depth-$k$ odd harmonic number, let $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ be the
Dirichlet beta function, let
$B = \mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \ldots, \beta(2), \beta(4), \ldots] \subseteq
\mathbb{C}$, and let $\varpi = 2 \int_0^1 dt / \sqrt{1 - t^4}$ be the lemniscate constant. For
integers $k \ge 0$, $p \ge 1$ and $m \ge 1$, the series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + 1/4)^p}$$
converges, and its sum equals $q + \varpi x$ for some rational number $q$ and some $x \in B$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, third statement (`integers-2026-A81-cor-10`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_quarter_sum_mem
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 4) ^ p)) ∧
      ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 4) ^ p) : ℝ) : ℂ) =
          q + (((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x
    := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨q, x, hx, hs⟩ := weighted k (l + 1) j
  let f (n : ℕ) := ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n + (l + 1)).choose (l + 1) : ℝ) * ((n : ℝ) + 1 / 4) ^ (j + 1))
  have h : HasSum (fun n => (f n : ℂ)) (q + period * x) := by
    refine hs.congr_fun fun n => ?_
    unfold f term weight
    rw [generalizedHyperharmonic_half_eq]
    push_cast
    rw [div_mul_eq_mul_div, div_div, div_div, mul_assoc]
  refine ⟨Complex.summable_ofReal.mp h.summable, q, x, hx, ?_⟩
  rw [Complex.ofReal_tsum]
  exact h.tsum_eq

end MetaMathlibExt
