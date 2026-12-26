/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dyadic upper bound for sums of reciprocals

An eventual counting bound by a constant times x/√(log x) bounds
the reciprocal sum up to 2^j by a constant times √j. On each shell
use the count at the upper endpoint and the reciprocal at the lower
endpoint.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Filter Real

private theorem root_step (j : ℕ) :
    (√((j : ℝ) + 1))⁻¹ ≤ 2 * (√((j : ℝ) + 1) - √j) := by
  have h : 0 < √((j : ℝ) + 1) := by positivity
  rw [← one_div, div_le_iff₀ h]
  nlinarith [sq_sqrt (Nat.cast_nonneg j), sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 1),
    sq_nonneg (√((j : ℝ) + 1) - √j)]

private theorem shell {A : Set ℕ} {D : ℝ} (hd : 0 < D) (j : ℕ)
    (h : ({n : ℕ | n ≤ 2 ^ (j + 1) ∧ n ∈ A}.ncard : ℝ) ≤
      D * (↑(2 ^ (j + 1) : ℕ) : ℝ) / √(log (↑(2 ^ (j + 1) : ℕ) : ℝ)))
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ 2 ^ (j + 1) ∧ n ∈ A) :
    ∑ n ∈ s with ¬n ≤ 2 ^ j, (n : ℝ)⁻¹ ≤
      4 * D / √(log 2) * (√(↑(j + 1 : ℕ) : ℝ) - √j) := by
  let t := s.filter fun n => ¬n ≤ 2 ^ j
  have hsub : (t : Set ℕ) ⊆ {n : ℕ | n ≤ 2 ^ (j + 1) ∧ n ∈ A} :=
    fun n hn => hs n (mem_filter.mp hn).1
  have hcard := Set.ncard_le_ncard hsub
    ((Set.finite_Iic _).subset (fun _ hn => hn.1))
  rw [Set.ncard_coe_finset] at hcard
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb : ∑ n ∈ t, (n : ℝ)⁻¹ ≤ (#t : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun n hn => inv_anti₀ (by positivity) ?_
    exact_mod_cast (not_le.mp (mem_filter.mp hn).2).le
  refine hb.trans ((mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hcard).trans h) (by positivity)).trans ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_add, Nat.cast_one,
    sqrt_mul (by positivity), pow_succ]
  calc
    _ = (2 * D / √(log 2)) * (√((j : ℝ) + 1))⁻¹ := by field_simp
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (root_step j) (by positivity))
      exact le_of_eq (by ring)

/-- For any set A of natural numbers with count up to x eventually
bounded by D x / √(log x) for a positive D, there exists a constant C
such that every finite subset of A up to 2^j has reciprocal sum at
most C √j for all sufficiently large natural j. -/
theorem dyadic_upper (A : Set ℕ) {D : ℝ} (hd : 0 < D)
    (h : ∀ᶠ x : ℕ in atTop, ({n : ℕ | n ≤ x ∧ n ∈ A}.ncard : ℝ) ≤ D * x / √(log x)) :
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ 2 ^ j ∧ n ∈ A) →
      ∑ n ∈ s, (n : ℝ)⁻¹ ≤ C * √j := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually h)
  let B : ℝ := 2 ^ m + 1
  let E := 4 * D / √(log 2)
  have hB : 0 ≤ B := by unfold B; positivity
  have he : 0 ≤ E := by
    have hl : 0 < log 2 := log_pos (by norm_num)
    unfold E
    positivity
  refine ⟨B + E, ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with j hj hj'
  have hb : B ≤ B * √j := le_mul_of_one_le_right hB (by
    simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ j by exact_mod_cast hj'))
  rw [add_mul]
  intro s hs
  refine le_trans ?_ (add_le_add_left hb (E * √j))
  clear hj' hb
  induction j, hj using Nat.le_induction generalizing s with
  | base =>
    have hsub : s ⊆ Iic (2 ^ m) := fun n hn => mem_Iic.mpr (hs n hn).1
    have hc := card_le_card hsub
    rw [Nat.card_Iic] at hc
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg he (sqrt_nonneg _)))
    have h' : ∑ n ∈ s, (n : ℝ)⁻¹ ≤ #s • (1 : ℝ) := by
      apply sum_le_card_nsmul
      intro n _
      rcases n with _ | n
      · simp
      exact inv_le_one_of_one_le₀ (by simp)
    rw [nsmul_eq_mul, mul_one] at h'
    exact h'.trans (by unfold B; exact_mod_cast hc)
  | succ j hj ih =>
    rw [← sum_filter_add_sum_filter_not s (fun n => n ≤ 2 ^ j)]
    have h₁ := ih (s.filter fun n => n ≤ 2 ^ j) fun n hn =>
      ⟨(mem_filter.mp hn).2, (hs n (mem_filter.mp hn).1).2⟩
    have h₂ := shell hd j (hm _ (hj.trans (Nat.le_succ j))) s hs
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold E
    ring

end MathlibExt.NumberTheory.SquarefullSums
