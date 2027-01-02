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
# Odd harmonic sums at the three-quarter shift

The sums of order `1 / 2` at the shift `3 / 4` without a binomial weight follow from the beta and
polygamma values in `MathlibExt.NumberTheory.HyperharmonicEulerSums.BetaPeriods`. A recurrence
then introduces the reciprocal binomial coefficient, with a rational boundary term.

## References

* [P. T. Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*
  ((1.8), p. 3 and Corollary 10, p. 19)][young2026parametric].
-/

namespace MetaMathlibExt

open Real

namespace OddHarmonicPeriods

local notation "B" => eulerSumBetaPeriodAlgebra

private lemma rat_mem (q : ℚ) : (q : ℂ) ∈ B := (B).algebraMap_mem q

private noncomputable def weight (k p m n : ℕ) : ℂ :=
  generalizedHyperharmonic n k (1 / 2) / (((n + m).choose m : ℂ) * (n + 3 / 4 : ℂ) ^ p)

private def Represented (k p m : ℕ) : Prop :=
  ∃ q : ℚ, ∃ x ∈ B, HasSum (weight k p m)
    (q + ((π / (2 * ∫ t in (0 : ℝ)..1, (√(1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x)

private lemma unweighted (k p : ℕ) : Represented k (p + 1) 0 := by
  obtain ⟨x, hx, h⟩ := exists_hasSum_generalizedHyperharmonic_eq_beta_mul
    eulerSumBetaPeriodAlgebra (a := 3 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun n _ hz => polygamma_quarters_mem_eulerSumBetaPeriodAlgebra n
      (by norm_num at hz ⊢; tauto)) k p
  rw [beta_quarters_eq_lemniscate.2, Complex.ofReal_mul, mul_comm (Complex.ofReal 2),
    mul_assoc] at h
  refine ⟨0, ((2 : ℝ) : ℂ) * x, (B).mul_mem (by simp) hx, ?_⟩
  rw [Rat.cast_zero, zero_add]
  exact h.congr_fun fun n => by
    rw [show (1 - ((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num]
    simp [weight]

open hyperharmonicEulerSum_duality in
private lemma rational_boundary (k m : ℕ) : Represented k 0 (m + 1) := by
  have hs := (boundary_hasSum (1 / 2) m k (by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])).mul_left ((m : ℂ) + 1)
  refine ⟨((m : ℚ) + 1) * (1 / (m + 1 - 1 / 2 : ℚ) ^ (k + 1)), 0, (B).zero_mem, ?_⟩
  rw [mul_zero, add_zero]
  push_cast
  refine hs.congr_fun fun n => ?_
  rw [weight, harmonic_eq_coeff, boundary, pow_zero, mul_one,
    Nat.cast_choose ℂ (by omega : m + 1 ≤ n + (m + 1)), Nat.add_sub_cancel,
    ← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne : (n : ℂ) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + m)
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [Nat.factorial_ne_zero]

-- Splitting n+m+1 into (n+3/4) + (m+1/4) removes one of the two denominators.
private lemma weight_step (k p m n : ℕ) :
    weight k (p + 1) (m + 1) n =
      (((m : ℂ) + 1) * weight k (p + 1) m n - weight k p (m + 1) n) / (m + 1 / 4 : ℂ) := by
  have h₁ : (m : ℂ) + 1 / 4 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h₂ : (n : ℂ) + 3 / 4 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₃ : ((n + m).choose m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ n + m)).ne'
  have h₄ : ((n + (m + 1)).choose (m + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ n + (m + 1))).ne'
  have h : ((n : ℂ) + 3 / 4 + (m + 1 / 4)) * (n + m).choose m =
      ((n + (m + 1)).choose (m + 1) : ℂ) * (m + 1) := by
    rw [← Nat.add_assoc, show (n : ℂ) + 3 / 4 + (m + 1 / 4) = n + m + 1 by ring]
    exact_mod_cast Nat.add_one_mul_choose_eq (n + m) m
  unfold weight
  generalize (n : ℂ) + 3 / 4 = x at h₂ h ⊢
  generalize (m : ℂ) + 1 / 4 = y at h₁ h ⊢
  rw [pow_succ]
  field_simp
  linear_combination generalizedHyperharmonic n k (1 / 2) * h

private lemma weighted_step {k p m : ℕ} (hu : Represented k (p + 1) m)
    (hv : Represented k p (m + 1)) : Represented k (p + 1) (m + 1) := by
  obtain ⟨q, x, hx, hu⟩ := hu
  obtain ⟨r, y, hy, hv⟩ := hv
  let d : ℚ := m + 1 / 4
  have hs := ((hu.mul_left ((m : ℂ) + 1)).sub hv).div_const (d : ℂ)
  refine ⟨((m + 1 : ℚ) * q - r) / d, _, (B).mul_mem
    ((B).sub_mem ((B).mul_mem ((B).add_mem ((B).natCast_mem m) (B).one_mem) hx) hy)
    (rat_mem d⁻¹), ?_⟩
  convert hs.congr_fun (g := weight k (p + 1) (m + 1)) (fun n => by
    rw [weight_step]; dsimp [d]; push_cast; rfl) using 1
  push_cast
  ring

private lemma weighted (k p : ℕ) : ∀ m, Represented k (p + 1) (m + 1) := by
  have step (i : ℕ) (h : ∀ m, Represented k i (m + 1)) : ∀ m, Represented k (i + 1) (m + 1) := by
    intro m
    induction m with
    | zero => exact weighted_step (unweighted k i) (h 0)
    | succ m ih => exact weighted_step ih (h (m + 1))
  induction p with
  | zero => exact step 0 (rational_boundary k)
  | succ p ih => exact step (p + 1) ih

end OddHarmonicPeriods

open OddHarmonicPeriods in
/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ at the shift $3/4$.** Let $O_n(k)$
denote the depth-$k$ odd harmonic number, let $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ be the
Dirichlet beta function, let
$B = \mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \ldots, \beta(2), \beta(4), \ldots] \subseteq
\mathbb{C}$, and let $\varpi = 2 \int_0^1 dt / \sqrt{1 - t^4}$ be the lemniscate constant. For
integers $k \ge 0$, $p \ge 1$ and $m \ge 1$, the series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + 3/4)^p}$$
converges, and its sum equals $q + (\pi / \varpi) x$ for some rational number $q$ and some
$x \in B$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, fourth statement (`integers-2026-A81-cor-10`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_three_quarter_sum_mem
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 3 / 4) ^ p)) ∧
      ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 3 / 4) ^ p) : ℝ) : ℂ) =
          q + ((π / (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨q, x, hx, hs⟩ := weighted k p m
  let f (n : ℕ) := ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n + (m + 1)).choose (m + 1) : ℝ) * ((n : ℝ) + 3 / 4) ^ (p + 1))
  have ht := hs.congr_fun (g := fun n => (f n : ℂ)) (by
    intro n
    rw [weight, generalizedHyperharmonic_half_eq]
    unfold f
    push_cast
    rw [div_mul_eq_mul_div, div_div, ← mul_assoc])
  refine ⟨Complex.summable_ofReal.mp ht.summable, q, x, hx, ?_⟩
  rw [Complex.ofReal_tsum]
  exact ht.tsum_eq

end MetaMathlibExt
