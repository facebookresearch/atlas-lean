/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.Data.Set.Density
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Natural density by periodic approximation

A periodic test has a bounded counting error relative to its mean over
one period. If such tests can approximate membership in a set of natural
numbers with arbitrarily small upper density of errors, the sequence of
proportions is Cauchy.
-/

public section

open Finset Filter

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma periodic_error (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    {D : ℕ} (hd : 0 < D) (hp : Function.Periodic f D) :
    ∃ d : ℝ, ∀ N : ℕ, |(∑ n ∈ range N, f n) - d * N| ≤ D := by
  let d := (∑ n ∈ range D, f n) / (D : ℝ)
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hs (N : ℕ) : 0 ≤ ∑ n ∈ range N, f n ∧ ∑ n ∈ range N, f n ≤ (N : ℝ) :=
    ⟨sum_nonneg (fun n _ => (hf n).1), by
      simpa using sum_le_sum (s := range N) fun n _ => (hf n).2⟩
  have hd₀ : 0 ≤ d := div_nonneg (hs D).1 hd'.le
  have hd₁ : d ≤ 1 := (div_le_one hd').mpr (hs D).2
  have he : d * D = ∑ n ∈ range D, f n := div_mul_cancel₀ _ hd'.ne'
  refine ⟨d, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N < D
    · have hn : (N : ℝ) ≤ D := by exact_mod_cast h.le
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ (by positivity)).trans ((hs N).2.trans hn),
        (sub_le_self _ (hs N).1).trans
          ((mul_le_of_le_one_left (by positivity) hd₁).trans hn)⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have hm := ih m (by omega)
      rw [sum_range_add, Nat.cast_add, mul_add, he, add_sub_add_left_eq_sub]
      simpa only [add_comm D, hp _] using hm

private lemma compare_indicator (S T : Set ℕ) (E : Finset ℕ) (N : ℕ)
    (h : ∀ n < N, n ∉ E → (n ∈ S ↔ n ∈ T)) :
    |((S ∩ Set.Iio N).ncard : ℝ) - ∑ n ∈ range N, T.indicator (fun _ => (1 : ℝ)) n| ≤ E.card := by
  classical
  have he : S ∩ Set.Iio N = ↑((range N).filter fun n => n ∈ S) := by
    ext n
    simp [and_comm]
  rw [he, Set.ncard_coe_finset, ← sum_boole, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (n : ℕ) (hn : n ∈ range N) :
      |(if n ∈ S then (1 : ℝ) else 0) - T.indicator (fun _ => (1 : ℝ)) n| ≤
        if n ∈ E then 1 else 0 := by
    by_cases hE : n ∈ E
    · simp only [Set.indicator, hE, ite_true]
      split_ifs <;> norm_num
    · simp [hE, h n (mem_range.mp hn) hE, Set.indicator]
  refine (sum_le_sum hh).trans ?_
  rw [sum_boole, Nat.cast_le]
  exact card_le_card fun _ hn => (mem_filter.mp hn).2

/-- Let `S` be a set of natural numbers. For each `ε > 0`, suppose there
is a periodic membership test with positive period and a natural `C`
such that for every `N` the test agrees with `S` below `N` outside a finite
set of size at most `C + ε N`. Then `S` has natural density. -/
theorem density_of_periodic_tests (S : Set ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (T : Set ℕ) (D C : ℕ), 0 < D ∧
      Function.Periodic (· ∈ T) D ∧ ∀ N : ℕ, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ C + ε * N ∧ ∀ n < N, n ∉ E → (n ∈ S ↔ n ∈ T)) :
    ∃ d : ℝ, S.HasDensity d := by
  classical
  simp_rw [Set.hasDensity_nat_iff]
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨T, D, C, hd, ht, he⟩ := h (ε / 4) (by positivity)
  let f := T.indicator (fun _ => (1 : ℝ))
  have hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1 := by
    intro n
    simp only [f, Set.indicator]
    split <;> simp
  have hp : Function.Periodic f D := by
    intro n
    simp only [f, Set.indicator, ht n]
  obtain ⟨d, hb⟩ := periodic_error f hf hd hp
  obtain ⟨K, hk⟩ := exists_nat_gt (4 * ((C : ℝ) + D) / ε)
  have hw (N : ℕ) (hn : K ≤ N) : |((S ∩ Set.Iio N).ncard : ℝ) / N - d| < ε / 2 := by
    have hu := hk.trans_le (Nat.cast_le.mpr hn)
    have hn' : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hu
    obtain ⟨E, hl, hh⟩ := he N
    have hl' := (compare_indicator S T E N hh).trans hl
    have hm := (abs_sub_le _ _ _).trans (add_le_add hl' (hb N))
    rw [div_sub' hn'.ne', mul_comm (N : ℝ) d, abs_div,
      abs_of_pos hn', div_lt_iff₀ hn']
    linarith [(div_lt_iff₀ hε).mp hu]
  refine ⟨K, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  refine (abs_sub_le _ d _).trans_lt ?_
  rw [abs_sub_comm d]
  linarith [hw m hm, hw n hn]

end MathlibExt.NumberTheory.SquarefreeBinomial
