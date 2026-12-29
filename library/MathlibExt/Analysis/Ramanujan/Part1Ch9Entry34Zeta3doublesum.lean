/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry8Arcsin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Basic
import MathlibExt.Combinatorics.Enumerative.BinomialInversion

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 9

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch9

namespace Entry34Zeta3doublesum

open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory
open Entry8Arcsin (chapter9OddHarmonic)

noncomputable section

def chapter9Entry34LeftTerm (x : ℝ) (k : ℕ) : ℝ :=
  (x / (1 + x)) ^ (k + 1) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)

def chapter9Entry34RightTerm (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 *
      chapter9OddHarmonic (k + 1) * x ^ (k + 1) /
    ((2 * k + 1).factorial : ℝ)

private lemma chapter9OddHarmonic_le (n : ℕ) :
    chapter9OddHarmonic n ≤ (n : ℝ) := by
  unfold chapter9OddHarmonic
  calc ∑ j ∈ range n, 1 / ((2 * j + 1 : ℕ) : ℝ)
      ≤ ∑ _j ∈ range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have h1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left 1 (2 * j)
        have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by linarith
        exact (div_le_one hpos).mpr h1
    _ = (n : ℝ) := by simp

private lemma chapter9centralRatio_le_fact (k : ℕ) :
    (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ)) ^ 2 ≤
      (((2 * k + 1).factorial : ℕ) : ℝ) := by
  have hnat : ∀ k : ℕ, 2 ^ (2 * k) * k.factorial * k.factorial ≤
      (2 * k + 1).factorial := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      have eL : (2 : ℕ) ^ (2 * (k + 1)) * (k + 1).factorial * (k + 1).factorial
          = (2 ^ (2 * k) * k.factorial * k.factorial) *
            (2 ^ 2 * (k + 1) * (k + 1)) := by
        rw [hexp, pow_add, Nat.factorial_succ]; ring
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have eR : (2 * (k + 1) + 1).factorial
          = ((2 * k + 1).factorial) * ((2 * (k + 1) + 1) * (2 * (k + 1))) := by
        rw [Nat.factorial_succ, h2, Nat.factorial_succ]; ring
      rw [eL, eR]
      have hle2 : 2 ^ 2 * (k + 1) * (k + 1)
          ≤ (2 * (k + 1) + 1) * (2 * (k + 1)) := by
        calc 2 ^ 2 * (k + 1) * (k + 1)
            = 4 * ((k + 1) * (k + 1)) := by ring
          _ ≤ 4 * ((k + 1) * (k + 1)) + 2 * (k + 1) :=
              Nat.le_add_right _ _
          _ = (2 * (k + 1) + 1) * (2 * (k + 1)) := by ring
      exact mul_le_mul ih hle2 (Nat.zero_le _) (Nat.zero_le _)
  have hle := hnat k
  have hR : (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (k.factorial : ℝ) ≤
      ((((2 * k + 1).factorial : ℕ)) : ℝ) := by
    exact_mod_cast hle
  calc (2 : ℝ) ^ (2 * k) * ((k.factorial : ℝ)) ^ 2
      = (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (k.factorial : ℝ) := by ring
    _ ≤ ((((2 * k + 1).factorial : ℕ)) : ℝ) := hR

private lemma summable_chapter9Entry34LeftTerm (x : ℝ)
    (hx : |x / (1 + x)| < 1) :
    Summable (chapter9Entry34LeftTerm x) := by
  have hnorm : ‖|x / (1 + x)|‖ < 1 := by rw [Real.norm_eq_abs, abs_abs]; exact hx
  have hgeo : Summable (fun k : ℕ => |x / (1 + x)| ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hnorm)
  apply Summable.of_norm_bounded hgeo
  intro k
  unfold chapter9Entry34LeftTerm
  have hb : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 (2 * k)
  have h1 : (1 : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2) := one_le_pow₀ hb
  have hd0 : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by positivity
  simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_div]
  rw [abs_of_nonneg hd0]
  exact div_le_self (by positivity : (0 : ℝ) ≤ (|x| / |1 + x|) ^ (k + 1)) h1

private lemma summable_chapter9Entry34RightTerm (x : ℝ)
    (hx : |x| < 1) :
    Summable (chapter9Entry34RightTerm x) := by
  have habs1 : ‖|x|‖ < 1 := by rw [Real.norm_eq_abs, abs_abs]; exact hx
  have hpoly : Summable (fun k : ℕ => ((k : ℝ) + 1) * |x| ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * |x| ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 habs1
    have h1' : Summable (fun k : ℕ => (k : ℝ) * |x| ^ k) := by
      simpa using h1
    have h2 : Summable (fun k : ℕ => |x| ^ k) :=
      summable_geometric_of_norm_lt_one habs1
    have h3 := (h1'.add h2).mul_left |x|
    have heq : (fun k : ℕ => ((k : ℝ) + 1) * |x| ^ (k + 1))
        = (fun k : ℕ => |x| * ((k : ℝ) * |x| ^ k + |x| ^ k)) := by
      funext k; ring
    rw [heq]; exact h3
  apply Summable.of_norm_bounded hpoly
  intro k
  have hHnn := Entry8Arcsin.oddHarmonic_nonneg (k + 1)
  have hHle : chapter9OddHarmonic (k + 1) ≤ ((k : ℝ) + 1) := by
    have h := chapter9OddHarmonic_le (k + 1)
    push_cast at h ⊢
    linarith
  have hFpos : (0 : ℝ) < ((((2 * k + 1).factorial : ℕ)) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * k + 1)
  have hcle : (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 /
      ((((2 * k + 1).factorial : ℕ)) : ℝ) ≤ 1 := by
    rw [div_le_one hFpos]
    exact chapter9centralRatio_le_fact k
  have e3 : |(((k.factorial : ℕ)) : ℝ)| = (((k.factorial : ℕ)) : ℝ) :=
    abs_of_nonneg (by exact_mod_cast Nat.zero_le (k.factorial))
  have e4 : |chapter9OddHarmonic (k + 1)| = chapter9OddHarmonic (k + 1) :=
    abs_of_nonneg hHnn
  have e6 : |((((2 * k + 1).factorial : ℕ)) : ℝ)| =
      ((((2 * k + 1).factorial : ℕ)) : ℝ) :=
    abs_of_nonneg (by exact_mod_cast Nat.zero_le ((2 * k + 1).factorial))
  unfold chapter9Entry34RightTerm
  simp only [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one,
    one_pow, abs_two, e3, e4, e6, one_mul]
  calc (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 *
          chapter9OddHarmonic (k + 1) * |x| ^ (k + 1) /
          ((((2 * k + 1).factorial : ℕ)) : ℝ)
      = ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 /
          ((((2 * k + 1).factorial : ℕ)) : ℝ)) *
          (chapter9OddHarmonic (k + 1) * |x| ^ (k + 1)) := by ring
    _ ≤ 1 * (chapter9OddHarmonic (k + 1) * |x| ^ (k + 1)) := by
        apply mul_le_mul_of_nonneg_right hcle
        exact mul_nonneg hHnn (by positivity)
    _ = chapter9OddHarmonic (k + 1) * |x| ^ (k + 1) := by ring
    _ ≤ ((k : ℝ) + 1) * |x| ^ (k + 1) := by
        apply mul_le_mul_of_nonneg_right hHle (by positivity)

private def chapter9Central (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) ^ 2 / ((((2 * n + 1).factorial : ℕ)) : ℝ)

private def chapter9AltOddRecip (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)

private def chapter9AltOddRecipSq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (n.choose k : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2)

private lemma chapter9Central_pos (n : ℕ) : 0 < chapter9Central n := by
  unfold chapter9Central
  apply div_pos _ _ <;> positivity

private lemma chapter9Central_le_one (n : ℕ) : chapter9Central n ≤ 1 := by
  unfold chapter9Central
  have hFpos : (0 : ℝ) < ((((2 * n + 1).factorial : ℕ)) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 1)
  rw [div_le_one hFpos]
  exact chapter9centralRatio_le_fact n

private lemma chapter9Central_zero : chapter9Central 0 = 1 := by
  unfold chapter9Central
  norm_num

private lemma chapter9AltOddRecip_zero : chapter9AltOddRecip 0 = 1 := by
  unfold chapter9AltOddRecip
  rw [Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Nat.choose_self,
    Nat.cast_one, one_mul]
  norm_num

private lemma chapter9S1_term (n k : ℕ) (hk : k ≤ n) :
    (2 * (n : ℝ) + 3)
          * ((-1 : ℝ) ^ k * (((n + 1).choose k : ℕ) : ℝ)
            / (((2 * k + 1 : ℕ)) : ℝ))
      - 2 * ((n : ℝ) + 1)
          * ((-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / (((2 * k + 1 : ℕ)) : ℝ))
      = (-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ) := by
  have hpos : (0 : ℝ) < (((2 * k + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.succ_pos (2 * k)
  have hne : ((((2 * k + 1 : ℕ))) : ℝ) ≠ 0 := ne_of_gt hpos
  have hCnat : n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k) :=
    Nat.choose_mul_succ_eq n k
  have hC : ((n.choose k : ℕ) : ℝ) * ((n : ℝ) + 1)
      = ((((n + 1).choose k : ℕ)) : ℝ) * ((((n + 1 - k : ℕ))) : ℝ) := by
    exact_mod_cast hCnat
  have hsub : ((((n + 1 - k : ℕ))) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast
    ring
  rw [hsub] at hC
  have h2k1 : ((((2 * k + 1 : ℕ))) : ℝ) = 2 * (k : ℝ) + 1 := by
    push_cast
    ring
  have hmain : (2 * (n : ℝ) + 3) * ((((n + 1).choose k : ℕ)) : ℝ)
      - 2 * ((n : ℝ) + 1) * (((n.choose k : ℕ)) : ℝ)
      = ((((n + 1).choose k : ℕ)) : ℝ) * (2 * (k : ℝ) + 1) := by
    linear_combination -2 * hC
  have hLHS :
      (2 * (n : ℝ) + 3)
            * ((-1 : ℝ) ^ k * (((n + 1).choose k : ℕ) : ℝ)
              / (((2 * k + 1 : ℕ)) : ℝ))
        - 2 * ((n : ℝ) + 1)
            * ((-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
              / (((2 * k + 1 : ℕ)) : ℝ))
        = ((-1 : ℝ) ^ k
            * ((2 * (n : ℝ) + 3) * ((((n + 1).choose k : ℕ)) : ℝ)
              - 2 * ((n : ℝ) + 1) * (((n.choose k : ℕ)) : ℝ)))
          / ((((2 * k + 1 : ℕ))) : ℝ) := by
    field_simp
  rw [hLHS, hmain, h2k1]
  field_simp

private lemma chapter9AltBinomSum_zero (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) 1 m
  simp only [neg_add_cancel, one_pow, mul_one] at h
  rw [zero_pow hm] at h
  exact h.symm

private lemma chapter9AltOddRecip_succ (n : ℕ) :
    chapter9AltOddRecip (n + 1)
      = 2 * (n + 1) / (2 * n + 3) * chapter9AltOddRecip n := by
  have hne : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  have h0 : (2 * (n : ℝ) + 3) * chapter9AltOddRecip (n + 1)
      - 2 * ((n : ℝ) + 1) * chapter9AltOddRecip n = 0 := by
    unfold chapter9AltOddRecip
    have hCtop0 : n.choose (n + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have htop0 : (-1 : ℝ) ^ (n + 1) * ((n.choose (n + 1) : ℕ) : ℝ)
        / ((((2 * (n + 1) + 1 : ℕ))) : ℝ) = 0 := by
      simp only [hCtop0, Nat.cast_zero, mul_zero, zero_div]
    have hext : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ))
        = ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) := by
      have h := Finset.sum_range_succ
        (fun k => (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
          / ((((2 * k + 1 : ℕ))) : ℝ)) (n + 1)
      simp only [htop0, add_zero] at h
      exact h.symm
    rw [hext, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hsum : (∑ k ∈ Finset.range (n + 1 + 1),
          ((2 * (n : ℝ) + 3)
              * ((-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ)
                / ((((2 * k + 1 : ℕ))) : ℝ))
            - 2 * ((n : ℝ) + 1)
              * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
                / ((((2 * k + 1 : ℕ))) : ℝ))))
        = ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
      by_cases hkn : k ≤ n
      · exact chapter9S1_term n k hkn
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        simp only [Nat.choose_self, hCtop0, Nat.cast_one, Nat.cast_zero,
          mul_zero, zero_div, mul_one]
        have hpos3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
        have hne3 : (2 : ℝ) * n + 3 ≠ 0 := ne_of_gt hpos3
        have h2k : ((((2 * (n + 1) + 1 : ℕ))) : ℝ)
            = 2 * (n : ℝ) + 3 := by
          push_cast
          ring
        rw [h2k]
        field_simp
        ring
    rw [hsum]
    exact chapter9AltBinomSum_zero (n + 1) (by omega)
  have h1 : (2 * (n : ℝ) + 3) * chapter9AltOddRecip (n + 1)
      = 2 * ((n : ℝ) + 1) * chapter9AltOddRecip n := by
    linarith
  field_simp
  linear_combination h1

private lemma chapter9Central_succ (n : ℕ) :
    chapter9Central (n + 1) = 2 * (n + 1) / (2 * n + 3) * chapter9Central n := by
  have hFn : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  have hF2 : ((2 * (n + 1) + 1).factorial : ℝ)
      = (2 * n + 3) * (2 * n + 2) * (((2 * n + 1).factorial : ℕ) : ℝ) := by
    have e1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    have e2 : 2 * n + 2 = (2 * n + 1) + 1 := by omega
    have hnat : (2 * (n + 1) + 1).factorial
        = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ]
      have e3 : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
      rw [e3]
      ring
    exact_mod_cast hnat
  have hexp : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (2 : ℝ) ^ (2 * n) := by
    have e : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [e, pow_add]
    ring
  have hFpos : (0 : ℝ) < ((((2 * n + 1).factorial : ℕ)) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 1)
  have hne1 : ((((2 * n + 1).factorial : ℕ)) : ℝ) ≠ 0 := ne_of_gt hFpos
  have hne2 : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  have hne3 : (2 : ℝ) * n + 2 ≠ 0 := by positivity
  unfold chapter9Central
  rw [hFn, hF2, hexp]
  field_simp
  ring

private lemma chapter9AltOddRecip_eq_central (n : ℕ) :
    chapter9AltOddRecip n = chapter9Central n := by
  induction n with
  | zero =>
    rw [chapter9AltOddRecip_zero, chapter9Central_zero]
  | succ n ih =>
    rw [chapter9AltOddRecip_succ, chapter9Central_succ, ih]

private lemma chapter9AltOddRecipSq_zero :
    chapter9AltOddRecipSq 0 = 1 := by
  unfold chapter9AltOddRecipSq
  rw [Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.choose_self, Nat.cast_one, one_mul]
  norm_num

private lemma chapter9OddHarmonic_one : chapter9OddHarmonic 1 = 1 := by
  unfold chapter9OddHarmonic
  rw [Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

private lemma chapter9OddHarmonic_succ (n : ℕ) :
    chapter9OddHarmonic (n + 2)
      = chapter9OddHarmonic (n + 1)
        + 1 / ((((2 * (n + 1) + 1 : ℕ))) : ℝ) := by
  unfold chapter9OddHarmonic
  have e : n + 2 = (n + 1) + 1 := by omega
  rw [e, Finset.sum_range_succ]

private lemma chapter9CentralHarmonic_succ (n : ℕ) :
    chapter9Central (n + 1) * chapter9OddHarmonic (n + 2)
      = 2 * (n + 1) / (2 * n + 3)
          * (chapter9Central n * chapter9OddHarmonic (n + 1))
        + 2 * (n + 1) / (2 * n + 3) ^ 2 * chapter9Central n := by
  have hne : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  have hC := chapter9Central_succ n
  have hH := chapter9OddHarmonic_succ n
  have enat : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  rw [enat] at hH
  have hcast : ((((2 * n + 3 : ℕ))) : ℝ) = 2 * (n : ℝ) + 3 := by
    push_cast
    ring
  rw [hcast] at hH
  rw [hC, hH]
  field_simp

private lemma chapter9S2_term (n k : ℕ) (hk : k ≤ n) :
    (2 * (n : ℝ) + 3)
          * ((-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
        - 2 * ((n : ℝ) + 1)
          * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
        - 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)
          * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ))
      = (-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ)
        / (2 * (n : ℝ) + 3) := by
  have hpos : (0 : ℝ) < (((2 * k + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.succ_pos (2 * k)
  have hne : ((((2 * k + 1 : ℕ))) : ℝ) ≠ 0 := ne_of_gt hpos
  have hne3 : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  have hCnat : n.choose k * (n + 1)
      = (n + 1).choose k * (n + 1 - k) :=
    Nat.choose_mul_succ_eq n k
  have hC : ((n.choose k : ℕ) : ℝ) * ((n : ℝ) + 1)
      = ((((n + 1).choose k : ℕ)) : ℝ)
        * ((((n + 1 - k : ℕ))) : ℝ) := by
    exact_mod_cast hCnat
  have hsub : ((((n + 1 - k : ℕ))) : ℝ)
      = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast
    ring
  rw [hsub] at hC
  have h2k1 : ((((2 * k + 1 : ℕ))) : ℝ) = 2 * (k : ℝ) + 1 := by
    push_cast
    ring
  have hmain : (2 * (n : ℝ) + 3) ^ 2
        * ((((n + 1).choose k : ℕ)) : ℝ)
        - 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3)
          * (((n.choose k : ℕ)) : ℝ)
        - 2 * ((n : ℝ) + 1) * (((n.choose k : ℕ)) : ℝ)
          * (2 * (k : ℝ) + 1)
      = ((((n + 1).choose k : ℕ)) : ℝ) * (2 * (k : ℝ) + 1) ^ 2 := by
    linear_combination -4 * ((n : ℝ) + (k : ℝ) + 2) * hC
  have hLHS :
      (2 * (n : ℝ) + 3)
            * ((-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ)
              / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
          - 2 * ((n : ℝ) + 1)
            * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
              / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
          - 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)
            * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
              / ((((2 * k + 1 : ℕ))) : ℝ))
        = (-1 : ℝ) ^ k
          * ((2 * (n : ℝ) + 3) ^ 2
            * ((((n + 1).choose k : ℕ)) : ℝ)
            - 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3)
              * (((n.choose k : ℕ)) : ℝ)
            - 2 * ((n : ℝ) + 1) * (((n.choose k : ℕ)) : ℝ)
              * (2 * (k : ℝ) + 1))
          / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 3)) := by
    rw [h2k1]
    field_simp
  rw [hLHS, hmain]
  field_simp

private lemma chapter9AltOddRecipSq_succ (n : ℕ) :
    chapter9AltOddRecipSq (n + 1)
      = 2 * (n + 1) / (2 * n + 3) * chapter9AltOddRecipSq n
        + 2 * (n + 1) / (2 * n + 3) ^ 2 * chapter9AltOddRecip n := by
  have hne : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  have h0 : (2 * (n : ℝ) + 3) ^ 2 * chapter9AltOddRecipSq (n + 1)
      - 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3)
        * chapter9AltOddRecipSq n
      - 2 * ((n : ℝ) + 1) * chapter9AltOddRecip n = 0 := by
    unfold chapter9AltOddRecipSq chapter9AltOddRecip
    have hCtop0 : n.choose (n + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have htopS2 : (-1 : ℝ) ^ (n + 1) * ((n.choose (n + 1) : ℕ) : ℝ)
        / ((((2 * (n + 1) + 1 : ℕ))) : ℝ) ^ 2 = 0 := by
      simp only [hCtop0, Nat.cast_zero, mul_zero, zero_div]
    have htopS1 : (-1 : ℝ) ^ (n + 1) * ((n.choose (n + 1) : ℕ) : ℝ)
        / ((((2 * (n + 1) + 1 : ℕ))) : ℝ) = 0 := by
      simp only [hCtop0, Nat.cast_zero, mul_zero, zero_div]
    have hextS2 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
        = ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2 := by
      have h := Finset.sum_range_succ
        (fun k => (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
          / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2) (n + 1)
      simp only [htopS2, add_zero] at h
      exact h.symm
    have hextS1 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ))
        = ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
            / ((((2 * k + 1 : ℕ))) : ℝ) := by
      have h := Finset.sum_range_succ
        (fun k => (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
          / ((((2 * k + 1 : ℕ))) : ℝ)) (n + 1)
      simp only [htopS1, add_zero] at h
      exact h.symm
    rw [hextS2, hextS1, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    have hsum : (∑ k ∈ Finset.range (n + 1 + 1),
          (((2 * (n : ℝ) + 3) ^ 2
              * ((-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ)
                / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2)
            - 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3)
              * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
                / ((((2 * k + 1 : ℕ))) : ℝ) ^ 2))
            - 2 * ((n : ℝ) + 1)
              * ((-1 : ℝ) ^ k * (((n.choose k : ℕ)) : ℝ)
                / ((((2 * k + 1 : ℕ))) : ℝ))))
        = ∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : ℝ) ^ k * ((((n + 1).choose k : ℕ)) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
      by_cases hkn : k ≤ n
      · have h := chapter9S2_term n k hkn
        have hne3 : (2 : ℝ) * n + 3 ≠ 0 := by positivity
        field_simp at h ⊢
        linear_combination h
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        simp only [Nat.choose_self, hCtop0, Nat.cast_one, Nat.cast_zero,
          mul_zero, zero_div, mul_one, mul_zero, sub_zero]
        have h2k : ((((2 * (n + 1) + 1 : ℕ))) : ℝ)
            = 2 * (n : ℝ) + 3 := by
          push_cast
          ring
        rw [h2k]
        field_simp
    rw [hsum]
    exact chapter9AltBinomSum_zero (n + 1) (by omega)
  field_simp
  linear_combination h0

private lemma chapter9AltOddRecipSq_eq (n : ℕ) :
    chapter9AltOddRecipSq n
      = chapter9Central n * chapter9OddHarmonic (n + 1) := by
  induction n with
  | zero =>
    rw [chapter9AltOddRecipSq_zero, chapter9Central_zero,
      chapter9OddHarmonic_one, one_mul]
  | succ n ih =>
    rw [chapter9AltOddRecipSq_succ, chapter9CentralHarmonic_succ,
      chapter9AltOddRecip_eq_central, ih]

private lemma chapter9LeftWeight_le_one (k : ℕ) :
    (1 : ℝ) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 (2 * k)
  have hb : (1 : ℝ) ≤ ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := one_le_pow₀ h1
  have hpos : (0 : ℝ) < ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := by positivity
  rw [div_le_one hpos]
  exact hb

private def chapter9F1 (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  (1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2))
    * (-1 : ℝ) ^ p.2
    * (((p.1 + p.2).choose p.1 : ℕ) : ℝ)
    * x ^ (p.1 + 1 + p.2)

/-- Let `t ≥ 0` with `2 * t < 1`, and let `a : ℕ → ℝ` be nonnegative with
`∑ n, a n * (2 * t) ^ n` summable. If `f : ℕ × ℕ → ℝ` satisfies
`‖f (k, j)‖ ≤ a k * C(k + j, k) * t ^ (k + 1 + j)` for all `k, j`, then `f` is summable. -/
private lemma chapter9summable_of_binom_bound (t : ℝ) (ht : 0 ≤ t) (h2t : 2 * t < 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hsum : Summable (fun n : ℕ => a n * (2 * t) ^ n))
    (f : ℕ × ℕ → ℝ)
    (hf : ∀ p : ℕ × ℕ,
      ‖f p‖ ≤ a p.1 * (((p.1 + p.2).choose p.1 : ℕ) : ℝ) * t ^ (p.1 + 1 + p.2)) :
    Summable f := by
  have hgeo : Summable (fun n : ℕ => (2 * t) ^ n) :=
    summable_geometric_of_lt_one (by positivity) h2t
  have hprod := hsum.mul_of_nonneg hgeo (fun n => mul_nonneg (ha n) (by positivity))
    (fun n => by positivity)
  have hG : Summable (fun p : ℕ × ℕ => t * ((a p.1 * (2 * t) ^ p.1) * (2 * t) ^ p.2)) :=
    hprod.mul_left t
  apply Summable.of_norm_bounded hG
  intro p
  have hCle : ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
    exact_mod_cast Nat.choose_le_two_pow (p.1 + p.2) p.1
  have ha1 := ha p.1
  calc ‖f p‖ ≤ a p.1 * (((p.1 + p.2).choose p.1 : ℕ) : ℝ) * t ^ (p.1 + 1 + p.2) := hf p
    _ ≤ a p.1 * (2 : ℝ) ^ (p.1 + p.2) * t ^ (p.1 + 1 + p.2) := by gcongr
    _ = t * ((a p.1 * (2 * t) ^ p.1) * (2 * t) ^ p.2) := by ring

private lemma chapter9F1_summable (x : ℝ) (hx : |x| < 1 / 2) :
    Summable (chapter9F1 x) := by
  have h2x : (2 : ℝ) * |x| < 1 := by linarith
  have hgeo : Summable (fun n : ℕ => (1 : ℝ) * (2 * |x|) ^ n) := by
    simpa only [one_mul] using summable_geometric_of_lt_one (by positivity) h2x
  apply chapter9summable_of_binom_bound |x| (abs_nonneg x) h2x (fun _ => 1)
    (fun _ => zero_le_one) hgeo
  intro p
  have hb0 : (0 : ℝ) ≤ 1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hb1 : (1 : ℝ) / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    have h := chapter9LeftWeight_le_one p.1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
  have hCnn : (0 : ℝ) ≤ ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ) := by positivity
  have hbn : ‖(1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) : ℝ)‖
      = 1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hb0]
  have hneg : ‖((-1 : ℝ) ^ p.2)‖ = 1 := by
    simp only [norm_pow, norm_neg, norm_one, one_pow]
  have hCn : ‖((((p.1 + p.2).choose p.1 : ℕ)) : ℝ)‖
      = ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hCnn]
  have hxn : ‖(x ^ (p.1 + 1 + p.2) : ℝ)‖ = |x| ^ (p.1 + 1 + p.2) := by
    rw [norm_pow, Real.norm_eq_abs]
  have hF : ‖chapter9F1 x p‖
      = (1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2))
        * 1 * ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ)
        * |x| ^ (p.1 + 1 + p.2) := by
    unfold chapter9F1
    simp only [norm_mul, hbn, hneg, hCn, hxn]
  rw [hF, mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hCnn) (by positivity)

private lemma chapter9F1_inner (x : ℝ) (hx1 : |x| < 1) (k : ℕ) :
    (∑' j, chapter9F1 x (k, j)) = chapter9Entry34LeftTerm x k := by
  have hy : ‖-x‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs]
    exact hx1
  have hbin := hasSum_choose_mul_geometric_of_norm_lt_one k hy
  have h1x : (1 : ℝ) - (-x) = 1 + x := by ring
  rw [h1x, one_div] at hbin
  have heq : ∀ j : ℕ, chapter9F1 x (k, j)
      = (1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1))
        * (((((k + j).choose k : ℕ)) : ℝ) * (-x) ^ j) := by
    intro j
    unfold chapter9F1
    have e1 : k + 1 + j = (k + 1) + j := by omega
    have e2 : x ^ (k + 1 + j) = x ^ (k + 1) * x ^ j := by
      rw [e1, pow_add]
    have e3 : (-1 : ℝ) ^ j * x ^ j = (-x) ^ j := by
      rw [neg_pow]
      ring
    calc (1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2))
            * (-1 : ℝ) ^ j * (((k + j).choose k : ℕ) : ℝ)
            * x ^ (k + 1 + j)
          = (1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1))
            * (((((k + j).choose k : ℕ)) : ℝ) * ((-1 : ℝ) ^ j * x ^ j)) := by
            rw [e2]
            ring
        _ = (1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1))
            * (((((k + j).choose k : ℕ)) : ℝ) * (-x) ^ j) := by
            rw [e3]
  have hHas : HasSum (fun j => chapter9F1 x (k, j))
      ((1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1))
        * (((1 + x) ^ (k + 1))⁻¹)) := by
    have hmul := hbin.mul_left
      (1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1))
    apply hmul.congr_fun
    intro j
    simpa only [Nat.add_comm k j] using heq j
  rw [hHas.tsum_eq]
  unfold chapter9Entry34LeftTerm
  rw [div_pow, div_eq_mul_inv]
  ring

private lemma chapter9NegOnePowSub (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
  have h2k : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    simp only [neg_one_sq, one_pow]
  have hn : n + k = (n - k) + 2 * k := by omega
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - k) := by
    rw [← pow_add, hn, pow_add, h2k, mul_one]
  exact hpow.symm

private lemma chapter9F1_fiber_term (x : ℝ) (n k : ℕ) (hk : k ≤ n) :
    chapter9F1 x (k, n - k)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ)
        / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)) * x ^ (n + 1) := by
  have hpos : (0 : ℝ) < ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) := by positivity
  have hne : ((((2 * k + 1 : ℕ)) : ℝ) ^ 2) ≠ 0 := ne_of_gt hpos
  have eadd : k + (n - k) = n := Nat.add_sub_cancel' hk
  have eexp : k + 1 + (n - k) = n + 1 := by omega
  have eC : ((k + (n - k)).choose k : ℕ) = n.choose k := by
    rw [eadd]
  have hneg := chapter9NegOnePowSub n k hk
  unfold chapter9F1
  rw [eC, eexp, hneg]
  field_simp

private lemma chapter9F1_fiber (x : ℝ) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n, chapter9F1 x (kl.1, kl.2))
      = chapter9Entry34RightTerm x n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => chapter9F1 x (k, j)) n]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      chapter9F1 x (k, n - k)
        = x ^ (n + 1) * ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ k
          * ((n.choose k : ℕ) : ℝ) / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2))) := by
    intro k hk
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [chapter9F1_fiber_term x n k hk]
    ring
  have hsum : (∑ k ∈ Finset.range (n + 1), chapter9F1 x (k, n - k))
      = x ^ (n + 1) * ((-1 : ℝ) ^ n * chapter9AltOddRecipSq n) := by
    unfold chapter9AltOddRecipSq
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm k hk]
  rw [hsum, chapter9AltOddRecipSq_eq]
  unfold chapter9Entry34RightTerm chapter9Central
  ring

/-- The sum of a summable family `f : ℕ × ℕ → ℝ` equals the sum over `n` of the finite
sums of `f` over the antidiagonal `{(k, l) | k + l = n}`. -/
private lemma chapter9tsum_eq_tsum_antidiagonal (f : ℕ × ℕ → ℝ) (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl := by
  refine (hf.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + p.2)).tsum_eq.symm.trans ?_
  apply tsum_congr
  intro n
  rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  exact tsum_congr_subtype f (fun p => (Finset.mem_antidiagonal (n := n) (a := p)).symm)

private lemma chapter9F1_tsum_fiber (x : ℝ) (hx : |x| < 1 / 2) :
    (∑' p : ℕ × ℕ, chapter9F1 x p)
      = ∑' n, ∑ kl ∈ Finset.antidiagonal n, chapter9F1 x (kl.1, kl.2) :=
  chapter9tsum_eq_tsum_antidiagonal (chapter9F1 x) (chapter9F1_summable x hx)

private lemma chapter9Dir1 (x : ℝ) (hx : |x| < 1 / 2) :
    (∑' k, chapter9Entry34LeftTerm x k)
      = ∑' k, chapter9Entry34RightTerm x k := by
  have hx1 : |x| < 1 := by linarith
  have hF := chapter9F1_summable x hx
  have hleft : (∑' p : ℕ × ℕ, chapter9F1 x p)
      = ∑' k, chapter9Entry34LeftTerm x k := by
    rw [hF.tsum_prod]
    simp only [chapter9F1_inner x hx1]
  have hright : (∑' p : ℕ × ℕ, chapter9F1 x p)
      = ∑' k, chapter9Entry34RightTerm x k := by
    rw [chapter9F1_tsum_fiber x hx]
    simp only [chapter9F1_fiber x]
  rw [← hleft, hright]

private def chapter9CoeffC (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * chapter9AltOddRecipSq n

private lemma chapter9CoeffC_bound (n : ℕ) :
    |chapter9CoeffC n| ≤ (n : ℝ) + 1 := by
  have hCnn := le_of_lt (chapter9Central_pos n)
  have hHnn := Entry8Arcsin.oddHarmonic_nonneg (n + 1)
  have hC1 := chapter9Central_le_one n
  have hH := chapter9OddHarmonic_le (n + 1)
  push_cast at hH
  unfold chapter9CoeffC
  rw [chapter9AltOddRecipSq_eq, abs_mul, abs_mul]
  have hneg : |(-1 : ℝ) ^ n| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [hneg, abs_of_nonneg hCnn, abs_of_nonneg hHnn, one_mul]
  calc chapter9Central n * chapter9OddHarmonic (n + 1)
      ≤ 1 * ((n : ℝ) + 1) :=
        mul_le_mul hC1 hH hHnn zero_le_one
    _ = (n : ℝ) + 1 := one_mul _

private lemma chapter9RightTerm_eq (x : ℝ) (n : ℕ) :
    chapter9Entry34RightTerm x n
      = chapter9CoeffC n * x ^ (n + 1) := by
  unfold chapter9Entry34RightTerm chapter9CoeffC
  rw [chapter9AltOddRecipSq_eq]
  unfold chapter9Central
  ring

private lemma chapter9CoeffC_eq_binom (n : ℕ) :
    chapter9CoeffC n
      = ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)
          * (1 / ((((2 * k + 1 : ℕ)) : ℝ) ^ 2)) := by
  unfold chapter9CoeffC chapter9AltOddRecipSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hneg := chapter9NegOnePowSub n k hk
  rw [hneg]
  ring

private def chapter9F2 (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  chapter9CoeffC p.1 * ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ)
    * (x / (1 + x)) ^ (p.1 + 1 + p.2)

private lemma chapter9F2_summable (x : ℝ)
    (ht : |x / (1 + x)| < 1 / 2) :
    Summable (chapter9F2 x) := by
  have h2t : (2 : ℝ) * |x / (1 + x)| < 1 := by linarith
  have h2tnn : (0 : ℝ) ≤ 2 * |x / (1 + x)| := by positivity
  have hnorm : ‖(2 * |x / (1 + x)| : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h2tnn]
    exact h2t
  have hgeo : Summable (fun n : ℕ => (2 * |x / (1 + x)|) ^ n) :=
    summable_geometric_of_norm_lt_one hnorm
  have harith : Summable
      (fun n : ℕ => ((n : ℝ) + 1) * (2 * |x / (1 + x)|) ^ n) := by
    have h1 : Summable
        (fun n : ℕ => (n : ℝ) ^ 1 * (2 * |x / (1 + x)|) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h1' : Summable
        (fun n : ℕ => (n : ℝ) * (2 * |x / (1 + x)|) ^ n) := by
      simpa using h1
    have h3 := h1'.add hgeo
    have heq : (fun n : ℕ => ((n : ℝ) + 1) * (2 * |x / (1 + x)|) ^ n)
        = (fun n : ℕ => (n : ℝ) * (2 * |x / (1 + x)|) ^ n
          + (2 * |x / (1 + x)|) ^ n) := by
      funext n; ring
    rw [heq]; exact h3
  apply chapter9summable_of_binom_bound |x / (1 + x)| (abs_nonneg _) h2t
    (fun n => (n : ℝ) + 1) (fun n => by positivity) harith
  intro p
  have hCnn : (0 : ℝ)
      ≤ ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ) := by positivity
  have hc := chapter9CoeffC_bound p.1
  have hcn : ‖chapter9CoeffC p.1‖ = |chapter9CoeffC p.1| :=
    Real.norm_eq_abs _
  have hCn : ‖((((p.1 + p.2).choose p.1 : ℕ)) : ℝ)‖
      = ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hCnn]
  have htn : ‖((x / (1 + x)) ^ (p.1 + 1 + p.2) : ℝ)‖
      = |x / (1 + x)| ^ (p.1 + 1 + p.2) := by
    rw [norm_pow, Real.norm_eq_abs]
  have hF : ‖chapter9F2 x p‖
      = |chapter9CoeffC p.1| * ((((p.1 + p.2).choose p.1 : ℕ)) : ℝ)
        * |x / (1 + x)| ^ (p.1 + 1 + p.2) := by
    unfold chapter9F2
    simp only [norm_mul, hcn, hCn, htn]
  rw [hF]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hCnn) (by positivity)

private lemma chapter9F2_inner (x : ℝ) (ht1 : |x / (1 + x)| < 1)
    (h1x : (0 : ℝ) < 1 + x) (n : ℕ) :
    (∑' i, chapter9F2 x (n, i)) = chapter9Entry34RightTerm x n := by
  have htN : ‖x / (1 + x)‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact ht1
  have hbin := hasSum_choose_mul_geometric_of_norm_lt_one n htN
  rw [one_div] at hbin
  have hne : (1 : ℝ) + x ≠ 0 := ne_of_gt h1x
  have h1t : (1 : ℝ) - x / (1 + x) = 1 / (1 + x) := by
    rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
  have heq : ∀ i : ℕ, chapter9F2 x (n, i)
      = (chapter9CoeffC n * (x / (1 + x)) ^ (n + 1))
        * (((((n + i).choose n : ℕ)) : ℝ) * (x / (1 + x)) ^ i) := by
    intro i
    unfold chapter9F2
    have e1 : n + 1 + i = (n + 1) + i := by omega
    have e2 : (x / (1 + x)) ^ (n + 1 + i)
        = (x / (1 + x)) ^ (n + 1) * (x / (1 + x)) ^ i := by
      rw [e1, pow_add]
    rw [e2]
    ring
  have hHas : HasSum (fun i => chapter9F2 x (n, i))
      ((chapter9CoeffC n * (x / (1 + x)) ^ (n + 1))
        * (((1 - x / (1 + x)) ^ (n + 1))⁻¹)) := by
    have hmul := hbin.mul_left
      (chapter9CoeffC n * (x / (1 + x)) ^ (n + 1))
    apply hmul.congr_fun
    intro i
    simpa only [Nat.add_comm n i] using heq i
  rw [hHas.tsum_eq, chapter9RightTerm_eq, h1t,
    div_pow, div_pow, one_pow, inv_div, div_one]
  have hpow : ((1 : ℝ) + x) ^ (n + 1) ≠ 0 := pow_ne_zero _ hne
  rw [mul_assoc, div_mul_cancel₀ _ hpow]

private lemma chapter9F2_fiber (x : ℝ) (m : ℕ) :
    (∑ kl ∈ Finset.antidiagonal m, chapter9F2 x (kl.1, kl.2))
      = chapter9Entry34LeftTerm x m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => chapter9F2 x (k, j)) m]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      chapter9F2 x (k, m - k)
        = (x / (1 + x)) ^ (m + 1)
          * (((m.choose k : ℕ) : ℝ) * chapter9CoeffC k) := by
    intro k hk
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    have eadd : k + (m - k) = m := Nat.add_sub_cancel' hk
    have eexp : k + 1 + (m - k) = m + 1 := by omega
    have eC : (k + (m - k)).choose k = m.choose k := by rw [eadd]
    unfold chapter9F2
    rw [eC, eexp]
    ring
  have hsum : (∑ k ∈ Finset.range (m + 1), chapter9F2 x (k, m - k))
      = (x / (1 + x)) ^ (m + 1)
        * (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℕ) : ℝ) * chapter9CoeffC k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm k hk]
  have hinv := (MetaMathlibExt.binomial_inversion_iff
    (fun k => 1 / (((2 * k + 1 : ℕ) : ℝ) ^ 2)) chapter9CoeffC).mpr chapter9CoeffC_eq_binom m
  rw [hsum, ← hinv]
  unfold chapter9Entry34LeftTerm
  ring

private lemma chapter9F2_tsum_fiber (x : ℝ)
    (ht : |x / (1 + x)| < 1 / 2) :
    (∑' p : ℕ × ℕ, chapter9F2 x p)
      = ∑' m, ∑ kl ∈ Finset.antidiagonal m, chapter9F2 x (kl.1, kl.2) :=
  chapter9tsum_eq_tsum_antidiagonal (chapter9F2 x) (chapter9F2_summable x ht)

private lemma chapter9Dir2 (x : ℝ) (h1x : (0 : ℝ) < 1 + x)
    (ht : |x / (1 + x)| < 1 / 2) :
    (∑' k, chapter9Entry34LeftTerm x k)
      = ∑' k, chapter9Entry34RightTerm x k := by
  have ht1 : |x / (1 + x)| < 1 := by linarith
  have hF := chapter9F2_summable x ht
  have hleft : (∑' p : ℕ × ℕ, chapter9F2 x p)
      = ∑' m, chapter9Entry34LeftTerm x m := by
    rw [chapter9F2_tsum_fiber x ht]
    simp only [chapter9F2_fiber x]
  have hright : (∑' p : ℕ × ℕ, chapter9F2 x p)
      = ∑' n, chapter9Entry34RightTerm x n := by
    rw [hF.tsum_prod]
    simp only [chapter9F2_inner x ht1 h1x]
  rw [← hleft, hright]

/-- **Ramanujan's series identity with odd harmonic numbers (Entry 34).** For a natural number
$m$ let $O_m = \sum_{j=0}^{m-1} 1/(2j+1)$. Let $x$ be real with $-1/2 < x < 1$. Then
$1 + x > 0$, $|x| < 1$ and $|x/(1+x)| < 1$, the series
$\sum_{k \ge 0} \frac{1}{(2k+1)^2} \left(\frac{x}{1+x}\right)^{k+1}$ and
$\sum_{k \ge 0} \frac{(-1)^k\, 2^{2k} (k!)^2}{(2k+1)!} O_{k+1} x^{k+1}$ converge absolutely, and
their sums are equal.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 9.
-/
theorem ramanujan_part1_ch9_entry34_zeta3doublesum
    (x : ℝ) (hxLower : -(1 / 2 : ℝ) < x) (hxUpper : x < 1) :
    0 < 1 + x ∧
      |x| < 1 ∧
      |x / (1 + x)| < 1 ∧
      Summable (chapter9Entry34LeftTerm x) ∧
      Summable (chapter9Entry34RightTerm x) ∧
      (∑' k : ℕ, chapter9Entry34LeftTerm x k) =
        ∑' k : ℕ, chapter9Entry34RightTerm x k := by
  have h1x : (0 : ℝ) < 1 + x := by linarith
  have hx_abs : |x| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have ht_abs : |x / (1 + x)| < 1 := by
    rw [abs_div, abs_of_pos h1x, div_lt_one h1x, abs_lt]
    constructor <;> linarith
  refine ⟨h1x, hx_abs, ht_abs, summable_chapter9Entry34LeftTerm x ht_abs,
    summable_chapter9Entry34RightTerm x hx_abs, ?_⟩
  by_cases hx2 : |x| < 1 / 2
  · exact chapter9Dir1 x hx2
  · have hxge : (1 / 2 : ℝ) ≤ |x| := le_of_not_gt hx2
    have hxnn : (1 / 2 : ℝ) ≤ x := by
      by_cases hx0 : 0 ≤ x
      · rw [abs_of_nonneg hx0] at hxge
        exact hxge
      · push Not at hx0
        rw [abs_of_neg hx0] at hxge
        linarith
    have hpos : (0 : ℝ) < x / (1 + x) := div_pos (by linarith) h1x
    have ht2 : |x / (1 + x)| < 1 / 2 := by
      rw [abs_of_pos hpos, div_lt_iff₀ h1x]
      linarith
    exact chapter9Dir2 x h1x ht2

end
end Entry34Zeta3doublesum
end MathlibExt.Analysis.Ramanujan.Part1Ch9
end
