/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/--
**Dobinski's formula.** Let $B_n$ denote the $n$-th Bell number, the number of partitions of
an $n$-element set. For every natural number $n$, the real series $\sum_{k=0}^{\infty} k^n / k!$
is summable with sum $e \cdot B_n$, so $B_n = \frac{1}{e} \sum_{k=0}^{\infty} \frac{k^n}{k!}$.
At $n = 0$ the term $k = 0$ is $0^0 / 0! = 1$, matching the exponential series.

Proves `Wanted` entry `dobinski_formula_hasSum`.

Concept ID: `jis_dep_b5aac440aefd6e0d2de97890`.
Grounded record ID: `jis_grounded_f1b5718dcb195df798f06188`.
Source: `https://cs.uwaterloo.ca/journals/JIS/VOL14/Mezo/mezo9.tex`, lines 283-293.
Source file SHA-256: `dbddfbb43d2055fbdcfac511e341bda8ef2def13cb9d80ddd429b75ed1b02927`.
Source-text SHA-256: `f0df8e7588fe5cb6ca545ee2ce6973ea9dd1ffd15da7e303c1dadc9bc7d28a38`.
Corrected classical accounting: 2 mentions / 2 papers / 0 proof uses (2/2/0).
Only the classical Bell-number identity is stated here; the r-Bell generalizations are excluded.
-/
theorem dobinski_formula_hasSum (n : Nat) :
    HasSum (fun k : Nat => (k : Real) ^ n / (k.factorial : Real))
      (Real.exp 1 * (Nat.bell n : Real)) := by
  have e12 : Real.exp 1 * Real.exp (-1) = 1 := by
    calc Real.exp 1 * Real.exp (-1) = Real.exp ((1 : ℝ) + (-1)) :=
          (Real.exp_add 1 (-1)).symm
      _ = 1 := by
          have h01 : (1 : ℝ) + (-1) = 0 := by ring
          rw [h01, Real.exp_zero]
  have key : ∀ (N : ℕ) (m : ℕ), m ≤ N →
      HasSum (fun k : Nat => (k : Real) ^ m / (k.factorial : Real))
        (Real.exp 1 * (Nat.bell m : Real)) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      rw [Nat.bell_zero, Nat.cast_one, mul_one]
      have h2 : HasSum (fun k : ℕ => Real.exp (-1) / (k.factorial : ℝ)) 1 := by
        have h := ProbabilityTheory.hasSum_one_poissonMeasure (1 : NNReal)
        simpa using h
      have h3 := HasSum.mul_left (Real.exp 1) h2
      rw [mul_one] at h3
      refine HasSum.congr_fun h3 (fun k => ?_)
      simp only [pow_zero]
      rw [← mul_div_assoc, e12]
    | succ N ihN =>
      intro m hm
      by_cases hle : m ≤ N
      · exact ihN m hle
      · have hmeq : m = N + 1 := by omega
        subst hmeq
        -- Reverse the Bell recurrence so the index matches the exponent in the binomial sum.
        have bell_eq : (Nat.bell (N + 1) : ℝ) =
            ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Nat.bell i := by
          rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.cast_sum,
            ← Finset.sum_flip (fun i => (N.choose i : ℝ) * Nat.bell i)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.cast_mul, Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        -- Dropping the zero term leaves (j + 1)^N / j! after cancellation.
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero,
          zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero, bell_eq, Finset.mul_sum]
        simp_rw [mul_left_comm (Real.exp 1)]
        refine (hasSum_sum fun i hi =>
          (ihN i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).mul_left (N.choose i : ℝ)).congr_fun
          fun j => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ',
          mul_div_mul_left _ _ (by positivity : (j : ℝ) + 1 ≠ 0), add_pow, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, ← mul_div_assoc, mul_comm]
  exact key n n le_rfl

end MetaMathlibExt
