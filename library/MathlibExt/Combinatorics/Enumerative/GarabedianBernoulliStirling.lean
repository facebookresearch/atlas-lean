/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

section




private theorem aux_stirling (m t : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
      (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)
      = (-1 : ℚ) ^ m * (Nat.stirlingSecond m t : ℚ) := by
  induction m generalizing t with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.zero_add]
    cases t with
    | zero =>
      rw [Nat.stirlingSecond_self, Nat.stirlingSecond_zero]
    | succ t =>
      have h : (1 : ℕ) < t + 1 + 1 := by omega
      rw [Nat.stirlingSecond_eq_zero_of_lt h, Nat.stirlingSecond_zero_succ]
  | succ m ih =>
    have pascal : ∀ i : ℕ, ((m + 1).choose (i + 1) : ℚ)
        = (m.choose i : ℚ) + (m.choose (i + 1) : ℚ) := by
      intro i
      have h := Nat.choose_succ_succ m i
      exact_mod_cast h
    have hS2 : ∀ (t i : ℕ), (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ)
        = ((t : ℚ) + 1) * (Nat.stirlingSecond (i + 1) (t + 1) : ℚ) +
          (Nat.stirlingSecond (i + 1) t : ℚ) := by
      intro t i
      have h := Nat.stirlingSecond_succ_succ (i + 1) t
      exact_mod_cast h
    have key : ∀ t : ℕ, ∑ i ∈ Finset.range (m + 1 + 1),
          ((m + 1).choose i : ℚ) * (-1 : ℚ) ^ i *
          (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)
        = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
            (Nat.stirlingSecond (i + 1) (t + 1) : ℚ))
          - (((t : ℚ) + 1) * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) *
            (-1 : ℚ) ^ i * (Nat.stirlingSecond (i + 1) (t + 1) : ℚ))
            + (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              (Nat.stirlingSecond (i + 1) t : ℚ))) := by
      intro t
      have hQ : (∑ i ∈ Finset.range (m + 1), (m.choose (i + 1) : ℚ) *
            (-1 : ℚ) ^ (i + 1) * (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ))
          = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              (Nat.stirlingSecond (i + 1) (t + 1) : ℚ))
            - ((m.choose 0 : ℚ) * (-1 : ℚ) ^ 0 *
              (Nat.stirlingSecond (0 + 1) (t + 1) : ℚ)) := by
        have h1 : (∑ tt ∈ Finset.range (m + 1 + 1), (m.choose tt : ℚ) *
              (-1 : ℚ) ^ tt * (Nat.stirlingSecond (tt + 1) (t + 1) : ℚ))
            = (∑ i ∈ Finset.range (m + 1), (m.choose (i + 1) : ℚ) *
              (-1 : ℚ) ^ (i + 1) * (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ))
              + ((m.choose 0 : ℚ) * (-1 : ℚ) ^ 0 *
                (Nat.stirlingSecond (0 + 1) (t + 1) : ℚ)) :=
          Finset.sum_range_succ' _ _
        have h2 : (∑ tt ∈ Finset.range (m + 1 + 1), (m.choose tt : ℚ) *
              (-1 : ℚ) ^ tt * (Nat.stirlingSecond (tt + 1) (t + 1) : ℚ))
            = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)) := by
          rw [Finset.sum_range_succ]
          simp
        linarith [h1, h2]
      have hP : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) *
            (-1 : ℚ) ^ (i + 1) * (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ))
          = -((((t : ℚ) + 1) * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) *
            (-1 : ℚ) ^ i * (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)))
            + (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
              (Nat.stirlingSecond (i + 1) t : ℚ))) := by
        have hc : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℚ) *
              (-1 : ℚ) ^ (i + 1) * (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ)
            = -((((t : ℚ) + 1) * ((m.choose i : ℚ) * (-1 : ℚ) ^ i *
              (Nat.stirlingSecond (i + 1) (t + 1) : ℚ)))
              + ((m.choose i : ℚ) * (-1 : ℚ) ^ i *
                (Nat.stirlingSecond (i + 1) t : ℚ))) := by
          intro i _
          rw [hS2 t i, pow_succ]
          ring
        rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsplit : ∀ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℚ) *
            (-1 : ℚ) ^ (i + 1) * (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ)
          = ((m.choose i : ℚ) * (-1 : ℚ) ^ (i + 1) *
              (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ))
            + ((m.choose (i + 1) : ℚ) * (-1 : ℚ) ^ (i + 1) *
              (Nat.stirlingSecond (i + 1 + 1) (t + 1) : ℚ)) := by
        intro i _
        rw [pascal i]
        ring
      have hF0 : ((m + 1).choose 0 : ℚ) * (-1 : ℚ) ^ 0 *
            (Nat.stirlingSecond (0 + 1) (t + 1) : ℚ)
          = (m.choose 0 : ℚ) * (-1 : ℚ) ^ 0 *
            (Nat.stirlingSecond (0 + 1) (t + 1) : ℚ) := by
        simp [Nat.choose_zero_right]
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hsplit,
        Finset.sum_add_distrib, hP, hQ, hF0]
      ring
    cases t with
    | zero =>
      have hB0 : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
          (Nat.stirlingSecond (i + 1) 0 : ℚ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h : (Nat.stirlingSecond (i + 1) 0 : ℚ) = 0 :=
          by exact_mod_cast Nat.stirlingSecond_succ_zero i
        rw [h, mul_zero]
      rw [key 0, ih 0, hB0, Nat.stirlingSecond_succ_zero]
      simp
    | succ j =>
      have hrec := Nat.stirlingSecond_succ_succ m j
      rw [key (j + 1), ih (j + 1), ih j, hrec]
      have hneg : (-1 : ℚ) ^ (m + 1) = -(-1 : ℚ) ^ m := by
        rw [pow_succ]
        ring
      rw [hneg]
      push_cast
      ring

private theorem aux_swap (n : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 k, f k j
    = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, f k j := by
  apply Finset.sum_comm'
  intro k j
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

private theorem aux_inner (n j : ℕ) (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n, (n.choose k : ℚ) * (k : ℚ) * (-1 : ℚ) ^ (k - j) *
      (Nat.stirlingSecond k j : ℚ)
    = (n : ℚ) * (-1 : ℚ) ^ (n - j) * (Nat.stirlingSecond (n - 1) (j - 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Clear the common sign before extending the sum to all positive indices.
  apply mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℚ) ≠ 0))
  rw [mul_right_comm _ _ ((-1 : ℚ) ^ j), mul_assoc _ _ ((-1 : ℚ) ^ j),
    pow_sub_mul_pow _ hjn, Nat.add_sub_cancel, Finset.sum_mul]
  calc
    _ = ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℚ) * k * (-1 : ℚ) ^ k *
        Nat.stirlingSecond k j := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left hj1) ?_ ?_
      · intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
        simp [Nat.stirlingSecond_eq_zero_of_lt (show k < j by omega)]
      · intro k hk
        rw [mul_right_comm _ _ ((-1 : ℚ) ^ j), mul_assoc _ _ ((-1 : ℚ) ^ j),
          pow_sub_mul_pow _ (Finset.mem_Icc.mp hk).1]
    _ = -((m + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (-1 : ℚ) ^ i *
        Nat.stirlingSecond (i + 1) j := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_comm 1 i, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, pow_succ]
      ring
    _ = _ := by
      have h := aux_stirling m (j - 1)
      rw [Nat.sub_add_cancel hj1] at h
      rw [h, pow_succ]
      ring

private theorem aux_Fconv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
      ((k : ℚ) * ∑ j ∈ Finset.Icc 1 k,
        (((-1 : ℚ) ^ (k - j) * (Nat.factorial (j - 1) : ℚ) *
          (Nat.stirlingSecond k j : ℚ)) / (2 : ℚ) ^ (j - 1)))
      = -((n : ℚ) * ∑ j ∈ Finset.Icc 1 n,
        (((-1 : ℚ) ^ (n - j) * (Nat.factorial (j - 1) : ℚ) *
          (Nat.stirlingSecond n j : ℚ)) / (2 : ℚ) ^ (j - 1)))
        + (if n = 1 then (2 : ℚ) else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp
  by_cases h1 : n = 1
  · subst h1
    simp [Finset.sum_range_succ, Finset.Icc_self,
      Finset.sum_singleton, Nat.stirlingSecond_self]
    norm_num
  have hn : 1 ≤ n := by omega
  rw [ite_eq_right h1, add_zero, eq_neg_iff_add_eq_zero]
  simp_rw [Finset.mul_sum]
  rw [aux_swap, ← Finset.sum_add_distrib, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  -- At j = i + 1 the Stirling recurrence turns the two terms into a single difference.
  let F (i : ℕ) := (i.factorial : ℚ) / 2 ^ i * (-1 : ℚ) ^ (n - i) * Nat.stirlingSecond (n - 1) i
  calc
    _ = (n : ℚ) * 2 * ∑ i ∈ Finset.range n, (F (i + 1) - F i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_comm 1 i, Nat.add_sub_cancel]
      have hinner : (∑ k ∈ Finset.Icc (i + 1) n, (n.choose k : ℚ) *
            (k * ((-1 : ℚ) ^ (k - (i + 1)) * i.factorial * Nat.stirlingSecond k (i + 1) / 2 ^ i)))
          = (i.factorial : ℚ) / 2 ^ i *
            (n * (-1 : ℚ) ^ (n - (i + 1)) * Nat.stirlingSecond (n - 1) i) := by
        have h := aux_inner n (i + 1) hn (Nat.succ_pos _) hi'
        rw [Nat.add_sub_cancel] at h
        rw [← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hinner, Nat.stirlingSecond_succ_right n i h0]
      dsimp [F]
      rw [Nat.factorial_succ, pow_succ (2 : ℚ) i, show n - i = n - (i + 1) + 1 by omega,
        pow_succ (-1 : ℚ) (n - (i + 1))]
      push_cast
      field_simp
      ring
    _ = 0 := by
      have hstart : Nat.stirlingSecond (n - 1) 0 = 0 := by
        rw [show n - 1 = (n - 2).succ by omega, Nat.stirlingSecond_succ_zero]
      rw [Finset.sum_range_sub]
      simp [F, hstart, Nat.stirlingSecond_eq_zero_of_lt (show n - 1 < n by omega)]

private def aux_H (n : ℕ) : ℚ :=
  (n : ℚ) * ∑ j ∈ Finset.Icc 1 n,
    (((-1 : ℚ) ^ (n - j) * (Nat.factorial (j - 1) : ℚ) *
      (Nat.stirlingSecond n j : ℚ)) / (2 : ℚ) ^ (j - 1))

private def aux_G (n : ℕ) : ℚ :=
  2 * (1 - (2 : ℚ) ^ n) * bernoulli n

private theorem aux_Hrel (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_H k) + aux_H n
    = (if n = 1 then (2 : ℚ) else 0) := by
  unfold aux_H
  have h := aux_Fconv n
  linarith

private theorem aux_rescale_X :
    (PowerSeries.rescale 2) (PowerSeries.X : PowerSeries ℚ) = 2 • PowerSeries.X := by
  ext n
  by_cases hn : n = 1
  · subst hn
    simp [PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_X, hn]

private theorem aux_exp_sq : (PowerSeries.exp ℚ) ^ 2
    = (PowerSeries.rescale 2) (PowerSeries.exp ℚ) := by
  have h := PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2
  simpa using h

private theorem aux_B2ser :
    (PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * ((PowerSeries.exp ℚ) ^ 2 - 1)
      = 2 • PowerSeries.X := by
  have hB : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h := congrArg (fun x : PowerSeries ℚ => (PowerSeries.rescale 2) x) hB
  simp only [map_mul, map_sub, map_one] at h
  rw [← aux_exp_sq, aux_rescale_X] at h
  exact h

private theorem aux_exp_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
  intro h0
  have hc : (PowerSeries.coeff 1) (PowerSeries.exp ℚ - 1) = 0 := by
    rw [h0]
    simp
  simp [map_sub, PowerSeries.coeff_exp] at hc

private theorem aux_key :
    (PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ + 1)
      = 2 • (bernoulliPowerSeries ℚ) := by
  have hB : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  apply mul_left_cancel₀ aux_exp_ne
  calc (PowerSeries.exp ℚ - 1) *
        ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ + 1))
      = (PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * ((PowerSeries.exp ℚ) ^ 2 - 1) := by ring
    _ = 2 • PowerSeries.X := aux_B2ser
    _ = (PowerSeries.exp ℚ - 1) * (2 • bernoulliPowerSeries ℚ) := by
        rw [← hB]
        ring

private theorem aux_coeffB (k : ℕ) :
    (PowerSeries.coeff k) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ))
      = (2 : ℚ) ^ k * (bernoulli k / (Nat.factorial k : ℚ)) := by
  rw [PowerSeries.coeff_rescale]
  congr 1
  unfold bernoulliPowerSeries
  rw [PowerSeries.coeff_mk]
  simp

private theorem aux_coeffExp (j : ℕ) :
    (PowerSeries.coeff j) (PowerSeries.exp ℚ) = 1 / (Nat.factorial j : ℚ) := by
  rw [PowerSeries.coeff_exp]
  simp

private theorem aux_perterm (N k : ℕ) (hkn : k ≤ N) :
    (Nat.factorial N : ℚ) *
      (((2 : ℚ) ^ k * (bernoulli k / (Nat.factorial k : ℚ))) * (1 / (Nat.factorial (N - k) : ℚ)))
    = (N.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k := by
  have h := Nat.choose_mul_factorial_mul_factorial hkn
  have hfact : (N.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (N - k) : ℚ)
      = (Nat.factorial N : ℚ) := by exact_mod_cast h
  have hk0 : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hNk0 : (Nat.factorial (N - k) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (N - k)
  have hC : (Nat.factorial N : ℚ) / ((Nat.factorial k : ℚ) * (Nat.factorial (N - k) : ℚ))
      = (N.choose k : ℚ) := by
    rw [div_eq_iff (mul_ne_zero hk0 hNk0), ← mul_assoc]
    exact hfact.symm
  have ering : (Nat.factorial N : ℚ) *
      ((2 : ℚ) ^ k * (bernoulli k / (Nat.factorial k : ℚ)) * (1 / (Nat.factorial (N - k) : ℚ)))
      = ((Nat.factorial N : ℚ) / ((Nat.factorial k : ℚ) * (Nat.factorial (N - k) : ℚ))) *
        ((2 : ℚ) ^ k * bernoulli k) := by
    ring
  rw [ering, hC]
  ring

private theorem aux_diag (N : ℕ) : (Nat.factorial N : ℚ) *
    (PowerSeries.coeff N) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ))
    = (2 : ℚ) ^ N * bernoulli N := by
  rw [aux_coeffB]
  field_simp

private theorem aux_rhs (N : ℕ) : (Nat.factorial N : ℚ) *
    (PowerSeries.coeff N) (2 • bernoulliPowerSeries ℚ) = 2 * bernoulli N := by
  have e : (PowerSeries.coeff N) (2 • bernoulliPowerSeries ℚ)
      = 2 * (bernoulli N / (Nat.factorial N : ℚ)) := by
    simp [bernoulliPowerSeries, PowerSeries.coeff_mk]
  rw [e]
  field_simp

private theorem aux_main (N : ℕ) : (Nat.factorial N : ℚ) *
    (PowerSeries.coeff N) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * PowerSeries.exp ℚ)
    = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k := by
  have step1 : (PowerSeries.coeff N)
      ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * PowerSeries.exp ℚ)
      = ∑ k ∈ Finset.range (N + 1),
        (PowerSeries.coeff k) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ)) *
        (PowerSeries.coeff (N - k)) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (PowerSeries.coeff i) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ)) *
        (PowerSeries.coeff j) (PowerSeries.exp ℚ)) N]
  rw [step1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hkn : k ≤ N := by omega
  change (Nat.factorial N : ℚ) * ((PowerSeries.coeff k) _ * (PowerSeries.coeff (N - k)) _) = _
  rw [aux_coeffB, aux_coeffExp]
  exact aux_perterm N k hkn

private theorem aux_bernoulli_half (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k
    = (2 - (2 : ℚ) ^ N) * bernoulli N := by
  have hcoeff := congrArg
    (fun x : PowerSeries ℚ => (Nat.factorial N : ℚ) * (PowerSeries.coeff N) x) aux_key
  have split : (PowerSeries.coeff N)
      ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ + 1))
      = (PowerSeries.coeff N) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ) * PowerSeries.exp ℚ)
        + (PowerSeries.coeff N) ((PowerSeries.rescale 2) (bernoulliPowerSeries ℚ)) := by
    rw [mul_add, map_add, mul_one]
  rw [split, mul_add, aux_main, aux_diag, aux_rhs] at hcoeff
  linarith

private theorem aux_Grel (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_G k) + aux_G n
    = (if n = 1 then (2 : ℚ) else 0) := by
  unfold aux_G
  have hT := aux_bernoulli_half n
  have hS := sum_bernoulli n
  have e1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (2 * (1 - (2 : ℚ) ^ k) * bernoulli k))
      = 2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k)
        - 2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (2 : ℚ) ^ k * bernoulli k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have e2 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k)
      = (if n = 1 then (1 : ℚ) else 0) + bernoulli n := by
    rw [Finset.sum_range_succ, hS, Nat.choose_self, Nat.cast_one, one_mul]
  rw [e1, e2, hT]
  by_cases hn : n = 1
  · subst hn
    simp only [ite_true]
    ring
  · simp only [hn, ite_false]
    ring

private theorem aux_unique : ∀ n, aux_H n = aux_G n := by
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  have hHn := aux_Hrel n
  have hGn := aux_Grel n
  have eH : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_H k)
      = (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_H k) + aux_H n := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have eG : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * aux_G k)
      = (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_G k) + aux_G n := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hsum : (∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_H k)
      = ∑ k ∈ Finset.range n, (n.choose k : ℚ) * aux_G k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ih k hk]
  rw [eH, hsum] at hHn
  rw [eG] at hGn
  linarith

/-- **Garabedian's formula for the Bernoulli numbers, including $n = 0$.** For every natural
number $n$,

$$2(1 - 2^n) B_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $B_n$ is the $n$-th Bernoulli number, with $B_1 = -\frac{1}{2}$, and $S(n, k)$ is the
Stirling number of the second kind. At $n = 0$ both sides are $0$. -/
theorem garabedian_genocchi_formula_general (n : ℕ) :
    2 * (1 - (2 : ℚ) ^ n) * bernoulli n =
      n * ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) *
          Nat.stirlingSecond n k) / (2 : ℚ) ^ (k - 1) := by
  have h := aux_unique n
  unfold aux_H aux_G at h
  exact h.symm

set_option linter.unusedVariables false in
/-- **Garabedian's formula for the Bernoulli numbers.** For every natural number $n \ge 1$,

$$2(1 - 2^n) B_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $B_n$ is the $n$-th Bernoulli number, with $B_1 = -\frac{1}{2}$, and $S(n, k)$ is the
Stirling number of the second kind.

The identity also holds for $n = 0$, where both sides are $0$.

Proves `Wanted` entry `garabedian_genocchi_formula`.

Source: Schehrazade Zerroukhat and Laala Khaldi, "A Note on Explicit Formulas
for Bernoulli and Genocchi Numbers," Journal of Integer Sequences 28 (2025),
Article 25.6.7, equation (g19), lines 188–191 of the official TeX,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Zerroukhat/zerrou3.tex>,
which displays `2(1-2^n)B_n = G_n = n ∑ ...` and notes Garabedian's formula
is equivalent to it; this module formalizes the outer (Bernoulli-to-sum)
equality. Original: H. L. Garabedian, "A new formula for the Bernoulli
numbers," Bull. Amer. Math. Soc. 46 (1940), 531–533.
-/
@[nolint unusedArguments]
theorem garabedian_genocchi_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * (1 - (2 : ℚ) ^ n) * bernoulli n =
      n * ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) *
          Nat.stirlingSecond n k) / (2 : ℚ) ^ (k - 1) := by
  exact garabedian_genocchi_formula_general n

end

end MetaMathlibExt
