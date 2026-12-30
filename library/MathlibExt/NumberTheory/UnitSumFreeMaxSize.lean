/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.RoughNumbers

/-!
# Largest unit-sum-free subsets of `{1, …, N}` (Erdős Problem 300)

Let `A(N)` be the largest size of a set `A ⊆ {1, …, N}` such that no subset `S ⊆ A` has
`∑_{n ∈ S} 1/n = 1`. Then `A(N) / N → 1 - 1/e`.

## Main results

* `maxUnitSumFreeSizeAsymptotic_holds`: `A(N) = (1 - 1/e + o(1)) N`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.UnitSumFreeMaxSizeErdosProblem300Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #300, https://www.erdosproblems.com/300 (status SOLVED
(LEAN)). UnsolvedMath record UM-30006815 (`EP-300`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The estimate is the asymptotic `A(N) = (1 - 1/e + o(1)) N` recorded as the solution. Compared with
the formal-conjectures statement `ErdosProblems/300.lean` (identical statement; no code imported).
-/

open Filter Topology

/-- `A(N)`: the largest size of `A ⊆ {1, …, N}` with `∑_{n ∈ S} 1/n ≠ 1` for every `S ⊆ A`. -/
noncomputable def maxUnitSumFreeSize (N : ℕ) : ℕ :=
  sSup {m | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = m ∧ ∀ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n ≠ 1}

/-- Erdős Problem 300: `A(N) = (1 - 1/e + o(1)) N`. -/
def maxUnitSumFreeSizeAsymptotic : Prop :=
  Tendsto (fun N : ℕ => (maxUnitSumFreeSize N : ℝ) / N) atTop (𝓝 (1 - 1 / Real.exp 1))

/-- The sizes of unit-sum-free subsets of `{1, …, N}` are at most `N`. -/
private theorem bddAbove_unitSumFreeSizes (N : ℕ) :
    BddAbove {m | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = m ∧
      ∀ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n ≠ 1} :=
  ⟨N, fun _ ⟨A, hA, hm, _⟩ => hm ▸ (Finset.card_le_card hA).trans (by simp)⟩

/-- Some unit-sum-free subset of `{1, …, N}` has size `A(N)`. -/
private theorem exists_unitSumFree_card_eq (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = maxUnitSumFreeSize N ∧
      ∀ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n ≠ 1 :=
  Nat.sSup_mem (s := {m | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = m ∧
      ∀ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n ≠ 1})
    ⟨0, ∅, Finset.empty_subset _, rfl, fun S hS => by rw [Finset.subset_empty.1 hS]; simp⟩
    (bddAbove_unitSumFreeSizes N)

/-- Every unit-sum-free subset of `{1, …, N}` has size at most `A(N)`. -/
private theorem card_le_maxUnitSumFreeSize {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ∀ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n ≠ 1) : A.card ≤ maxUnitSumFreeSize N :=
  le_csSup (bddAbove_unitSumFreeSizes N) ⟨A, hA, rfl, hfree⟩

/-- `1 / (n + 1) < log (n + 1) - log n` for `n ≥ 1`. -/
private theorem one_div_add_one_lt_log_sub {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (n + 1) < Real.log (n + 1) - Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) / (n + 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by positivity)]
    linarith
  have h := Real.log_lt_sub_one_of_pos (x := (n : ℝ) / (n + 1)) (by positivity) hne
  rw [Real.log_div hn'.ne' (by positivity)] at h
  have h' : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by field_simp; ring
  linarith

/-- For `0 < M < N`, `∑_{M < n ≤ N} 1/n < log N - log M`. -/
private theorem sum_Ioc_one_div_lt_log_sub {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / n < Real.log N - Real.log M := by
  induction N, hMN using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.sum_empty, zero_add]
    push_cast
    exact one_div_add_one_lt_log_sub hM
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have := one_div_add_one_lt_log_sub (n := N) (by omega)
    push_cast
    linarith

/-- The integers in `(⌈N/e⌉, N]` have reciprocal sum less than `1`. -/
private theorem sum_Ioc_ceil_div_exp_lt_one (N : ℕ) :
    ∑ n ∈ Finset.Ioc ⌈(N : ℝ) / Real.exp 1⌉₊ N, (1 : ℝ) / n < 1 := by
  set M := ⌈(N : ℝ) / Real.exp 1⌉₊
  rcases Nat.lt_or_ge M N with h | h
  · have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hM0 : (0 : ℝ) < N / Real.exp 1 := by positivity
    have hlog : Real.log N - 1 ≤ Real.log M := by
      have := Real.log_le_log hM0 (Nat.le_ceil _)
      rwa [Real.log_div hN.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    have := sum_Ioc_one_div_lt_log_sub (Nat.ceil_pos.2 hM0) h
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact one_pos

/-- Lower bound: `N - N/e - 1 ≤ A(N)`. -/
private theorem sub_div_exp_sub_one_le_maxUnitSumFreeSize (N : ℕ) :
    (N : ℝ) - N / Real.exp 1 - 1 ≤ maxUnitSumFreeSize N := by
  set M := ⌈(N : ℝ) / Real.exp 1⌉₊
  have hfree : ∀ S ⊆ Finset.Ioc M N, ∑ n ∈ S, (1 : ℚ) / n ≠ 1 := by
    intro S hS h
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h'
    have := (Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => by positivity).trans_lt
      (sum_Ioc_ceil_div_exp_lt_one N)
    linarith
  have hsub : Finset.Ioc M N ⊆ Finset.Icc 1 N := fun n hn => by
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  have hcard : ((N - M : ℕ) : ℝ) ≤ maxUnitSumFreeSize N := by
    exact_mod_cast Nat.card_Ioc M N ▸ card_le_maxUnitSumFreeSize hsub hfree
  have hceil : (M : ℝ) < N / Real.exp 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsubcast : (N : ℝ) - M ≤ ((N - M : ℕ) : ℝ) := by
    rcases le_total M N with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
      exact_mod_cast h
  linarith

/-- `log (n + 1) - log n ≤ 1 / n` for `n ≥ 1`. -/
private theorem log_add_one_sub_log_le_one_div {n : ℕ} (hn : 0 < n) :
    Real.log (n + 1) - Real.log n ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
  rw [Real.log_div (by positivity) hn'.ne'] at h
  have h' : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  linarith

/-- For `M ≤ N`, `log (N + 1) - log (M + 1) ≤ ∑_{M < n ≤ N} 1/n`. -/
private theorem log_sub_log_le_sum_Ioc_one_div {M N : ℕ} (hMN : M ≤ N) :
    Real.log (N + 1) - Real.log (M + 1) ≤ ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / n := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top hMN]
    have := log_add_one_sub_log_le_one_div (n := N + 1) (by omega)
    push_cast at this ⊢
    linarith

/-- Shifting an interval up does not increase its reciprocal sum. -/
private theorem sum_Ioc_add_one_one_div_le (a b : ℕ) :
    ∑ n ∈ Finset.Ioc (a + 1) (b + 1), (1 : ℝ) / n ≤ ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / n := by
  rw [← Finset.map_add_right_Ioc a b 1, Finset.sum_map]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by
    have := (Finset.mem_Ioc.1 hn).1
    exact_mod_cast (show 0 < n by omega)
  simp only [addRightEmbedding_apply]
  push_cast
  exact one_div_le_one_div_of_le hn0 (by linarith)

/-- Among subsets of `{1, …, N}` of a given size, the top interval has the least reciprocal sum. -/
private theorem sum_Ioc_sub_card_one_div_le {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Ioc (N - A.card) N, (1 : ℝ) / n ≤ ∑ n ∈ A, (1 : ℝ) / n := by
  induction N generalizing A with
  | zero =>
    have : A = ∅ := Finset.subset_empty.1 (by simpa using hA)
    subst this
    simp
  | succ N ih =>
    by_cases hN : N + 1 ∈ A
    · have hA' : A.erase (N + 1) ⊆ Finset.Icc 1 N := by
        intro n hn
        obtain ⟨hne, hnA⟩ := Finset.mem_erase.1 hn
        have := Finset.mem_Icc.1 (hA hnA)
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
      have hpos : 0 < A.card := Finset.card_pos.2 ⟨_, hN⟩
      have key := ih hA'
      rw [Finset.card_erase_of_mem hN, show N - (A.card - 1) = N + 1 - A.card by omega] at key
      rw [Finset.sum_Ioc_succ_top (by omega), ← Finset.add_sum_erase A _ hN]
      linarith
    · have hA' : A ⊆ Finset.Icc 1 N := by
        intro n hn
        have := Finset.mem_Icc.1 (hA hn)
        have hne : n ≠ N + 1 := fun h => hN (h ▸ hn)
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
      have hcard : A.card ≤ N := (Finset.card_le_card hA').trans (by simp)
      have key := ih hA'
      rw [show N + 1 - A.card = N - A.card + 1 by omega]
      exact (sum_Ioc_add_one_one_div_le _ _).trans key

/-- A subset of `{1, …, N}` with `m` elements has reciprocal sum at least
`log (N + 1) - log (N - m + 1)`. -/
private theorem log_sub_log_le_sum_one_div {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    Real.log (N + 1) - Real.log ((N - A.card : ℕ) + 1) ≤ ∑ n ∈ A, (1 : ℝ) / n :=
  (log_sub_log_le_sum_Ioc_one_div (Nat.sub_le N A.card)).trans (sum_Ioc_sub_card_one_div_le hA)

/-- Chebyshev's bound in the form `π(⌊y⌋) ≤ 2 log 4 · y / log y + √y` for `y > 1`. -/
private theorem primeCounting_floor_le {y : ℝ} (hy : 1 < y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 2 * Real.log 4 * y / Real.log y + √y := by
  have h := Chebyshev.pi_le_log4_mul_div hy
  rw [Real.log_sqrt (by linarith)] at h
  have hlog : 0 < Real.log y := Real.log_pos hy
  have heq : Real.log 4 * y / (Real.log y / 2) = 2 * Real.log 4 * y / Real.log y := by
    field_simp
  linarith

open Classical in
/-- The integers `n ≤ N` with a prime factor `p > X` number at most `∑_{m ≤ N/(X+1)} π(N/m)`. -/
private theorem card_filter_exists_prime_dvd_gt_le (N X : ℕ) :
    ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ X < p ∧ p ∣ n).card ≤
      ∑ m ∈ Finset.Icc 1 (N / (X + 1)), Nat.primeCounting (N / m) := by
  classical
  calc _ ≤ ((Finset.Icc 1 (N / (X + 1))).biUnion fun m =>
        (Nat.primesLE (N / m)).image (m * ·)).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨hnI, p, hp, hXp, m, rfl⟩ := Finset.mem_filter.1 hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hnI
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · simp [h] at hn1
          · exact h
        rw [Finset.mem_biUnion]
        refine ⟨m, Finset.mem_Icc.2 ⟨hm, ?_⟩, Finset.mem_image.2 ⟨p, ?_, mul_comm m p⟩⟩
        · rw [Nat.le_div_iff_mul_le (by omega)]
          nlinarith
        · rw [Nat.mem_primesLE]
          exact ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by linarith), hp⟩
    _ ≤ ∑ m ∈ Finset.Icc 1 (N / (X + 1)), ((Nat.primesLE (N / m)).image (m * ·)).card :=
        Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun m _ =>
        Finset.card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le

open Classical in
/-- The integers `n ≤ N` divisible by `p ^ (log_p X + 1)` for some prime `p ≤ X` number at most
`π(X) · ⌊N / (X + 1)⌋`. -/
private theorem card_filter_exists_prime_le_pow_dvd_le (N X : ℕ) :
    ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ p ≤ X ∧
      p ^ (Nat.log p X + 1) ∣ n).card ≤
      Nat.primeCounting X * (N / (X + 1)) := by
  classical
  calc _ ≤ ((Nat.primesLE X).biUnion fun p =>
        (Finset.Icc 1 N).filter (p ^ (Nat.log p X + 1) ∣ ·)).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨hnI, p, hp, hpX, hd⟩ := Finset.mem_filter.1 hn
        exact Finset.mem_biUnion.2
          ⟨p, Nat.mem_primesLE.2 ⟨hpX, hp⟩, Finset.mem_filter.2 ⟨hnI, hd⟩⟩
    _ ≤ ∑ p ∈ Nat.primesLE X, ((Finset.Icc 1 N).filter (p ^ (Nat.log p X + 1) ∣ ·)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Nat.primesLE X, N / (X + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Nat.mem_primesLE.1 hp).2
        have hd : X + 1 ≤ p ^ (Nat.log p X + 1) := Nat.lt_pow_succ_log_self hp'.one_lt X
        have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.div_le_div_left hd (by omega)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.primesLE_card_eq_primeCounting]

/-- A prime-power divisor `q > x` of `n` gives a prime factor `p > ⌊x⌋` of `n`, or a prime
`p ≤ ⌊x⌋` with `p ^ (log_p ⌊x⌋ + 1) ∣ n`. -/
private theorem exists_prime_dvd_of_isPrimePow_dvd {x : ℝ} (hx : 0 ≤ x) {n q : ℕ}
    (hq : IsPrimePow q) (hqn : q ∣ n) (hxq : x < q) :
    (∃ p : ℕ, p.Prime ∧ ⌊x⌋₊ < p ∧ p ∣ n) ∨
      ∃ p : ℕ, p.Prime ∧ p ≤ ⌊x⌋₊ ∧ p ^ (Nat.log p ⌊x⌋₊ + 1) ∣ n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  by_cases hpX : ⌊x⌋₊ < p
  · exact Or.inl ⟨p, hp, hpX, (dvd_pow_self p hk.ne').trans hqn⟩
  · refine Or.inr ⟨p, hp, not_lt.1 hpX, (Nat.pow_dvd_pow p ?_).trans hqn⟩
    have hXq : ⌊x⌋₊ < p ^ k := by
      have : (⌊x⌋₊ : ℝ) < ((p ^ k : ℕ) : ℝ) := (Nat.floor_le hx).trans_lt hxq
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
    · rw [h0, Nat.log_zero_right]
      omega
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hpos.ne').2 hXq

open Classical in
/-- Few integers up to `N` have a large prime-power divisor: for every `η > 0` some `δ > 0` has,
for every large enough `N`, at most `η N` integers `n ∈ {1, …, N}` with a prime-power divisor
`q > N ^ (1 - δ)`. -/
private theorem exists_eventually_card_large_primePow_dvd_le {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
        (N : ℝ) ^ (1 - δ) < q).card : ℝ) ≤ η * N := by
  set δ : ℝ := min (1 / 4) (η / 16) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : δ ≤ η / 16 := min_le_right _ _
  refine ⟨δ, hδ0, ?_⟩
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hmain : 2 * Real.log 4 * δ / (1 - δ) ≤ η / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- The error term tends to zero.
  have hElim : Tendsto (fun N : ℕ => 4 * Real.log 4 / (1 - δ) * (Real.log N)⁻¹ +
      (N : ℝ) ^ (-(1 / 2 - δ)) + (N : ℝ) ^ (-((1 - δ) / 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
        (4 * Real.log 4 / (1 - δ)))
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 - δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-((1 - δ) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa using (h1.add h2).add h3
  filter_upwards [(tendsto_order.1 hElim).2 (η / 2) (by positivity), eventually_ge_atTop 2]
    with N hEN hN2
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) ^ (1 - δ) with hxdef
  set X : ℕ := ⌊x⌋₊ with hXdef
  set M : ℕ := N / (X + 1) with hMdef
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by linarith)
  have hxpos : 0 < x := by linarith
  have hxN : x ≤ N := by
    calc x ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = N := Real.rpow_one _
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogx : Real.log x = (1 - δ) * Real.log N := Real.log_rpow hNpos _
  have hlogxpos : 0 < Real.log x := Real.log_pos hx1
  have hXx : x < X + 1 := Nat.lt_floor_add_one x
  -- The bad integers split into the two kinds counted above.
  have hsplit : ((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ x < q) ⊆
      ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ X < p ∧ p ∣ n) ∪
        ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ p ≤ X ∧
          p ^ (Nat.log p X + 1) ∣ n) := by
    intro n hn
    obtain ⟨hnI, q, hq, hqn, hxq⟩ := Finset.mem_filter.1 hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases exists_prime_dvd_of_isPrimePow_dvd hxpos.le hq hqn hxq with h | h
    · exact Or.inl ⟨hnI, h⟩
    · exact Or.inr ⟨hnI, h⟩
  have hcard : (((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
      x < q).card : ℝ) ≤ (∑ m ∈ Finset.Icc 1 M, (Nat.primeCounting (N / m) : ℝ)) +
        (Nat.primeCounting X : ℝ) * (M : ℝ) := by
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ X < p ∧ p ∣ n).card ≤
        ∑ m ∈ Finset.Icc 1 M, Nat.primeCounting (N / m) :=
      card_filter_exists_prime_dvd_gt_le N X
    have h3 : ((Finset.Icc 1 N).filter fun n => ∃ p : ℕ, p.Prime ∧ p ≤ X ∧
        p ^ (Nat.log p X + 1) ∣ n).card ≤ Nat.primeCounting X * M :=
      card_filter_exists_prime_le_pow_dvd_le N X
    have : ((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ x < q).card ≤
        (∑ m ∈ Finset.Icc 1 M, Nat.primeCounting (N / m)) + Nat.primeCounting X * M := by
      omega
    exact_mod_cast this
  -- Each `π(N / m)` with `m ≤ M` is at most `2 log 4 · N / (m log x) + √N`.
  have hterm : ∀ m ∈ Finset.Icc 1 M, (Nat.primeCounting (N / m) : ℝ) ≤
      2 * Real.log 4 * N / Real.log x * (1 / m) + √N := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.1 hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmX : m * (X + 1) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hmM
    have hy : (X + 1 : ℝ) ≤ (N : ℝ) / m := by
      rw [le_div_iff₀ hmpos]
      have : ((m * (X + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hmX
      push_cast at this
      linarith
    have hy1 : 1 < (N : ℝ) / m := by linarith
    have hfl : ⌊(N : ℝ) / m⌋₊ = N / m := Nat.floor_div_eq_div N m
    have h := primeCounting_floor_le hy1
    rw [hfl] at h
    have hlogy : Real.log x ≤ Real.log ((N : ℝ) / m) := Real.log_le_log hxpos (by linarith)
    have hyN : (N : ℝ) / m ≤ N := div_le_self hNpos.le (by exact_mod_cast hm1)
    have h1 : 2 * Real.log 4 * ((N : ℝ) / m) / Real.log ((N : ℝ) / m) ≤
        2 * Real.log 4 * N / Real.log x * (1 / m) := by
      rw [show 2 * Real.log 4 * N / Real.log x * (1 / m) = 2 * Real.log 4 * ((N : ℝ) / m) /
        Real.log x by ring]
      exact div_le_div_of_nonneg_left (by positivity) hlogxpos hlogy
    have h2 : √((N : ℝ) / m) ≤ √N := Real.sqrt_le_sqrt hyN
    linarith
  have hMx : (M : ℝ) ≤ N / x := by
    calc (M : ℝ) ≤ (N : ℝ) / (X + 1 : ℕ) := Nat.cast_div_le
      _ ≤ N / x := by
        push_cast
        exact div_le_div_of_nonneg_left hNpos.le hxpos hXx.le
  have hsum1 : (∑ m ∈ Finset.Icc 1 M, (Nat.primeCounting (N / m) : ℝ)) ≤
      2 * Real.log 4 * N / Real.log x * (1 + δ * Real.log N) + M * √N := by
    have hharm : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / m ≤ 1 + Real.log M := by
      have h := harmonic_le_one_add_log M
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      simpa [one_div] using h
    have hlogM : Real.log M ≤ δ * Real.log N := by
      rcases Nat.eq_zero_or_pos M with h0 | hMpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        positivity
      · have hMpos' : (0 : ℝ) < M := by exact_mod_cast hMpos
        calc Real.log M ≤ Real.log (N / x) := Real.log_le_log hMpos' hMx
          _ = δ * Real.log N := by
            rw [Real.log_div hNpos.ne' hxpos.ne', hlogx]
            ring
    calc (∑ m ∈ Finset.Icc 1 M, (Nat.primeCounting (N / m) : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 M, (2 * Real.log 4 * N / Real.log x * (1 / m) + √N) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.log 4 * N / Real.log x * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / m + M * √N := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul]
          simp
      _ ≤ 2 * Real.log 4 * N / Real.log x * (1 + δ * Real.log N) + M * √N := by
          gcongr
          linarith
  have hsum2 : (Nat.primeCounting X : ℝ) * (M : ℝ) ≤
      (2 * Real.log 4 * x / Real.log x + √x) * (N / x) := by
    exact mul_le_mul (primeCounting_floor_le hx1) hMx (by positivity) (by positivity)
  have hI1 : √(N : ℝ) / x = (N : ℝ) ^ (-(1 / 2 - δ)) := by
    rw [Real.sqrt_eq_rpow, hxdef, ← Real.rpow_sub hNpos]
    congr 1
    ring
  have hI2 : √x / x = (N : ℝ) ^ (-((1 - δ) / 2)) := by
    rw [Real.sqrt_eq_rpow]
    calc x ^ (1 / 2 : ℝ) / x = x ^ ((1 / 2 : ℝ) - 1) := by
          rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ = (N : ℝ) ^ ((1 - δ) * ((1 / 2 : ℝ) - 1)) := by
          rw [hxdef, ← Real.rpow_mul hNpos.le]
      _ = _ := by
          congr 1
          ring
  have e3 : (2 * Real.log 4 * x / Real.log x + √x) * (N / x) =
      2 * Real.log 4 * N / Real.log x + N * (√x / x) := by
    field_simp
  have e1 : 2 * Real.log 4 * N / Real.log x * (1 + δ * Real.log N) +
      2 * Real.log 4 * N / Real.log x =
      N * (2 * Real.log 4 * δ / (1 - δ) + 4 * Real.log 4 / (1 - δ) * (Real.log N)⁻¹) := by
    rw [hlogx]
    have h1δ : (1 - δ) ≠ 0 := by linarith
    field_simp
    ring
  have e2 : (M : ℝ) * √N ≤ N * (√N / x) := by
    calc (M : ℝ) * √N ≤ (N / x) * √N := by gcongr
      _ = N * (√N / x) := by ring
  rw [hI1] at e2
  rw [hI2] at e3
  have hE := hEN
  calc (((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧ x < q).card : ℝ)
      ≤ N * (2 * Real.log 4 * δ / (1 - δ) + (4 * Real.log 4 / (1 - δ) * (Real.log N)⁻¹ +
          (N : ℝ) ^ (-(1 / 2 - δ)) + (N : ℝ) ^ (-((1 - δ) / 2)))) := by
        nlinarith [hcard, hsum1, hsum2, e1, e2, e3]
    _ ≤ N * (η / 2 + η / 2) := by
        gcongr
    _ = η * N := by ring

section

open Finset Real
open MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted

-- A second-moment bound for the number of integers avoiding a set of primes.

private noncomputable def hits (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0

private lemma hits_one (N p : ℕ) :
    ∑ n ∈ Ioc 0 N, (if p ∣ n then (1 : ℝ) else 0) = ((N / p : ℕ) : ℝ) := by
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one]

private lemma hits_lower (N : ℕ) (P : Finset ℕ) :
    (N : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) - P.card ≤ ∑ n ∈ Ioc 0 N, hits P n := by
  unfold hits
  rw [sum_comm, mul_sum, show (P.card : ℝ) = ∑ _ ∈ P, (1 : ℝ) by simp,
    ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [hits_one, ← div_eq_mul_inv, sub_le_iff_le_add]
  simpa only [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((N : ℝ) / p)).le

private lemma hits_pair (N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ Ioc 0 N, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) ≤
      (N : ℝ) * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) + if q = p then (N : ℝ) * (p : ℝ)⁻¹ else 0 := by
  by_cases he : q = p
  · subst q
    have h (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then (1 : ℝ) else 0) =
        if p ∣ n then 1 else 0 := by split <;> simp
    simp_rw [h]
    rw [hits_one, ite_true]
    exact le_add_of_nonneg_of_le (by positivity) (by rw [← div_eq_mul_inv]; exact Nat.cast_div_le)
  · have hc := (Nat.coprime_primes hp hq).mpr (Ne.symm he)
    have h (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) =
        if p * q ∣ n then 1 else 0 := by
      have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hiff, ite_mul, one_mul, zero_mul, ite_and]
    simp_rw [h]
    rw [hits_one, ite_eq_right he, add_zero, ← mul_inv, ← Nat.cast_mul, ← div_eq_mul_inv]
    exact Nat.cast_div_le

private lemma hits_second (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ n ∈ Ioc 0 N, (hits P n) ^ 2 ≤
      (N : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) ^ 2 + N * (∑ p ∈ P, (p : ℝ)⁻¹) := by
  simp only [hits, sq, sum_mul_sum]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [sum_comm, mul_sum]
  have h := sum_le_sum (fun q hq => hits_pair N (hP p hp) (hP q hq))
  simpa [sum_add_distrib, hp] using h

private lemma few_avoiding_primes {N : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card ≤ N) (hS : S ⊆ Ioc 0 N) (hmiss : ∀ n ∈ S, ∀ p ∈ P, ¬p ∣ n) :
    (S.card : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 3 * N := by
  let M := ∑ p ∈ P, (p : ℝ)⁻¹
  have hM : 0 ≤ M := by unfold M; positivity
  rcases hM.eq_or_lt with h | h
  · change (S.card : ℝ) * M ≤ _
    rw [← h, mul_zero]
    positivity
  have h1 := hits_lower N P
  have h2 := hits_second N hP
  have h3 : (S.card : ℝ) * M ^ 2 ≤ ∑ n ∈ Ioc 0 N, (hits P n - M) ^ 2 := by
    calc _ = ∑ n ∈ S, (hits P n - M) ^ 2 := by
            have hz (n) (hn : n ∈ S) : hits P n = 0 :=
              sum_eq_zero fun p hp => ite_eq_right (hmiss n hn p hp)
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun n hn => by rw [hz n hn, zero_sub, neg_sq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h3
  have h4 : (P.card : ℝ) ≤ N := by exact_mod_cast hcard
  apply (mul_le_mul_iff_left₀ h).mp
  change (N : ℝ) * M - P.card ≤ _ at h1
  change _ ≤ (N : ℝ) * M ^ 2 + N * M at h2
  change (S.card : ℝ) * M * M ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h1 hM, mul_le_mul_of_nonneg_right h4 hM]


private noncomputable def band (N : ℕ) (a b : ℝ) :=
  (Nat.primesLE ⌊(N : ℝ) ^ b⌋₊) \ Nat.primesLE ⌊(N : ℝ) ^ a⌋₊

private lemma band_spec {N p : ℕ} {a b : ℝ} (hp : p ∈ band N a b) :
    p.Prime ∧ (N : ℝ) ^ a < p ∧ (p : ℝ) ≤ (N : ℝ) ^ b := by
  obtain ⟨h, hn⟩ := mem_sdiff.mp hp
  obtain ⟨hl, hp'⟩ := Nat.mem_primesLE.mp h
  refine ⟨hp', ?_, (Nat.le_floor_iff (by positivity)).mp hl⟩
  exact (Nat.floor_lt (by positivity)).mp <| Nat.lt_of_not_ge fun h => hn <|
    Nat.mem_primesLE.mpr ⟨h, hp'⟩

private lemma band_card {N : ℕ} {a b : ℝ} {P : Finset ℕ} (hP : P ⊆ band N a b) :
    P.card ≤ ⌊(N : ℝ) ^ b⌋₊ := by
  have hs : P ⊆ Ioc 0 ⌊(N : ℝ) ^ b⌋₊ := fun p hp => by
    obtain ⟨h, _, hu⟩ := band_spec (hP hp)
    exact mem_Ioc.mpr ⟨h.pos, Nat.le_floor hu⟩
  simpa using card_le_card hs

private lemma band_weight {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ N : ℕ in atTop, C < ∑ p ∈ band N a b, (p : ℝ)⁻¹ := by
  obtain ⟨w, hw⟩ := exists_gt (max 0 (2 * C + 2))
  have hw' : 0 < w := (le_max_left _ _).trans_lt hw
  let a := b / exp w
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := div_lt_self hb (Real.one_lt_exp_iff.mpr hw')
  refine ⟨a, ha, hab, ?_⟩
  have hlog : log a = log b - w := by
    rw [show a = b / exp w from rfl, log_div hb.ne' (exp_pos _).ne', log_exp]
  have hlim (x : ℝ) (hx : 0 < x) :=
    tendsto_sum_log_inv_one_sub_inv_sub_log_log.comp
      ((tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(tendsto_order.mp (hlim b hb)).1 (eulerMascheroniConstant - 1) (by linarith),
    (tendsto_order.mp (hlim a ha)).2 (eulerMascheroniConstant + 1) (by linarith),
    eventually_gt_atTop 1] with N h1 h2 hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hlogN := log_pos hN'
  simp only [Function.comp_apply, log_rpow h0, log_mul hb.ne' hlogN.ne', log_mul ha.ne' hlogN.ne',
    hlog] at h1 h2
  have hsub := Nat.primesLE_mono (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN'.le hab.le))
  have hW : 2 * C < ∑ p ∈ band N a b, -log (1 - (p : ℝ)⁻¹) := by
    rw [band, sum_sdiff_eq_sub hsub]
    linarith [(le_max_right _ _).trans_lt hw]
  have hle : (∑ p ∈ band N a b, -log (1 - (p : ℝ)⁻¹)) ≤
      2 * ∑ p ∈ band N a b, (p : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (band_spec hp).1.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr
    have hx : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have h := Real.one_sub_inv_le_log_of_pos hx
    have hi : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hx]
      nlinarith [mul_nonneg (inv_nonneg.mpr hp0.le) (sub_nonneg.mpr hinv)]
    linarith
  linarith

private lemma band_dvd_weight {a b : ℝ} {N m : ℕ} (ha : 0 < a) (hN : 1 < N)
    (hm : 0 < m) (hmN : m ≤ N) (hsize : 1 / a ≤ (N : ℝ) ^ a) :
    ∑ p ∈ band N a b with p ∣ m, (p : ℝ)⁻¹ ≤ 1 := by
  let P := (band N a b).filter (· ∣ m)
  have hsub : P ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(band_spec (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, hm.ne'⟩
  have hprod : (∏ p ∈ P, p) ≤ N := Nat.le_of_dvd hm
    ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)) |>.trans hmN
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos (p) (hp : p ∈ P) : (0 : ℝ) < p := by
    exact_mod_cast (band_spec (mem_filter.mp hp).1).1.pos
  have hcard : (P.card : ℝ) ≤ 1 / a := by
    have h : (P.card : ℝ) * a * log N ≤ log N := by
      calc (P.card : ℝ) * a * log N = ∑ _ ∈ P, log ((N : ℝ) ^ a) := by
              rw [log_rpow (by linarith), sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ p ∈ P, log p := sum_le_sum fun p hp => log_le_log (by positivity)
              (band_spec (mem_filter.mp hp).1).2.1.le
        _ = log (∏ p ∈ P, (p : ℝ)) := (log_prod fun p hp => (hpos p hp).ne').symm
        _ ≤ log N := log_le_log (prod_pos hpos) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
    rw [le_div_iff₀ ha]
    exact le_of_mul_le_mul_right (by simpa using h) (log_pos hN')
  calc ∑ p ∈ P, (p : ℝ)⁻¹ ≤ ∑ _ ∈ P, ((N : ℝ) ^ a)⁻¹ := by
          refine sum_le_sum fun p hp => inv_anti₀ (by positivity) ?_
          exact (band_spec (mem_filter.mp hp).1).2.1.le
    _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
          exact hcard.trans hsize


open scoped _root_.ArithmeticFunction

-- The factors of n supported on small prime powers, and the remaining cofactor.

private def smallPart (Y n : ℕ) := Nat.gcd n (Nat.lcmUpto Y)
private def restPart (Y n : ℕ) := n / smallPart Y n

private lemma part_pos {n : ℕ} (hn : 0 < n) (Y : ℕ) : 0 < smallPart Y n :=
  Nat.gcd_pos_of_pos_left _ hn

private lemma part_mul (Y n : ℕ) : smallPart Y n * restPart Y n = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma rest_pos {n : ℕ} (hn : 0 < n) (Y : ℕ) : 0 < restPart Y n := by
  by_contra! h
  have := part_mul Y n
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at this
  omega

private lemma small_log {Y n : ℕ} (hY : 0 < Y) (hn : 0 < n) :
    log (smallPart Y n) = ∑ q ∈ Ioc 0 Y, if q ∣ n then Λ q else 0 := by
  let k := smallPart Y n
  have hk : k ≠ 0 := (part_pos hn _).ne'
  have hsub : (Ioc 0 Y).filter (· ∣ n) ⊆ k.divisors := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h2 (dvd_lcm (f := id)
      (mem_Icc.mpr (mem_Ioc.mp h1))), hk⟩
  rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
  symm
  refine sum_subset hsub fun q hq hq' => ?_
  by_contra hne
  obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have hd := (Nat.mem_divisors.mp hq).1
  have hdl : p ^ j ∣ Nat.lcmUpto Y := hd.trans (Nat.gcd_dvd_right _ _)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero Y),
    Nat.factorization_lcmUpto _ hp] at hdl
  exact hq' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hp.pos _,
    (Nat.pow_le_pow_right hp.pos hdl).trans (Nat.pow_log_le_self p hY.ne')⟩,
      hd.trans (Nat.gcd_dvd_left _ _)⟩)

private lemma sum_small_log (N : ℕ) {Y : ℕ} (hY : 0 < Y) :
    ∑ n ∈ Ioc 0 N, log (smallPart Y n) = ∑ q ∈ Ioc 0 Y, ((N / q : ℕ) : ℝ) * Λ q := by
  rw [sum_congr rfl (fun n hn => small_log hY (mem_Ioc.mp hn).1), sum_comm]
  exact sum_congr rfl fun q _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private lemma sum_small_log_le (N : ℕ) {Y : ℕ} (hY : 0 < Y) :
    ∑ n ∈ Ioc 0 N, log (smallPart Y n) ≤ 2 * N * log Y := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hlo : ∑ q ∈ Ioc 0 Y, ((Y / q : ℕ) : ℝ) * Λ q ≤ Y * log Y := by
    rw [← sum_small_log _ hY]
    have h := sum_le_card_nsmul (Ioc 0 Y) (fun n => log (smallPart Y n)) (log Y)
      fun n hn => log_le_log (by exact_mod_cast part_pos (mem_Ioc.mp hn).1 Y)
        (by exact_mod_cast (Nat.le_of_dvd (mem_Ioc.mp hn).1
          (show smallPart Y n ∣ n from Nat.gcd_dvd_left _ _)).trans (mem_Ioc.mp hn).2)
    simpa using h
  rw [sum_small_log N hY]
  apply le_of_mul_le_mul_left _ hY'
  rw [show (Y : ℝ) * (2 * N * log Y) = 2 * N * (Y * log Y) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
  have hq' := mem_Ioc.mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.1
  have hdiv : 1 ≤ Y / q := Nat.div_pos hq'.2 hq'.1
  have hy : (Y : ℝ) / q ≤ 2 * ((Y / q : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one ((Y : ℝ) / q)
    rw [Nat.floor_div_eq_div] at h
    linarith [show (1 : ℝ) ≤ ((Y / q : ℕ) : ℝ) by exact_mod_cast hdiv]
  calc (Y : ℝ) * ((N / q : ℕ) : ℝ) ≤ Y * ((N : ℝ) / q) := by gcongr; exact Nat.cast_div_le
    _ = N * ((Y : ℝ) / q) := by ring
    _ ≤ N * (2 * ((Y / q : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

private lemma rest_rough {Y n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ^ (Nat.log p (Y ^ 2) + 1) ∣ n) :
    (restPart (Y ^ 2) n).IsRough Y := by
  refine ⟨(rest_pos hn _).ne', fun p hp hd => ?_⟩
  by_contra! hle
  apply h p hp hle
  have hk := hp.factorization_pos_of_dvd (rest_pos hn _).ne' hd
  unfold restPart smallPart at hk
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hn.ne' (Nat.lcmUpto_ne_zero _), Finsupp.tsub_apply,
    Finsupp.inf_apply, Nat.factorization_lcmUpto _ hp] at hk
  rw [hp.pow_dvd_iff_le_factorization hn.ne']
  omega

open Classical in
private lemma card_not_rough {N Y : ℕ} (hY : 0 < Y) :
    (((Ioc 0 N).filter fun n => ¬(restPart (Y ^ 2) n).IsRough Y).card : ℝ) ≤ N / (Y : ℝ) := by
  classical
  let E (p : ℕ) := (Ioc 0 N).filter (p ^ (Nat.log p (Y ^ 2) + 1) ∣ ·)
  have hsub : (Ioc 0 N).filter (fun n => ¬(restPart (Y ^ 2) n).IsRough Y) ⊆
      (Nat.primesLE Y).biUnion E := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    by_contra h
    apply h2 (rest_rough (mem_Ioc.mp h1).1 ?_)
    exact fun p hp hle hd => h (mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hle, hp⟩,
      mem_filter.mpr ⟨h1, hd⟩⟩)
  have hcard : (Nat.primesLE Y).card ≤ Y := by
    have hsub' : Nat.primesLE Y ⊆ Ioc 0 Y := fun p hp => mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    simpa using card_le_card hsub'
  have he : ∑ p ∈ Nat.primesLE Y, (E p).card ≤ Y * (N / Y ^ 2) := by
    calc _ ≤ ∑ _ ∈ Nat.primesLE Y, N / Y ^ 2 := by
           refine sum_le_sum fun p hp => ?_
           rw [show (E p).card = _ from Nat.Ioc_filter_dvd_card_eq_div _ _]
           exact Nat.div_le_div_left (Nat.lt_pow_succ_log_self
             (Nat.prime_of_mem_primesLE hp).one_lt (Y ^ 2)).le (by positivity)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; gcongr
  have hlt := (card_le_card hsub).trans (card_biUnion_le.trans he)
  rw [le_div_iff₀ (by positivity)]
  have hle : (((Ioc 0 N).filter fun n => ¬(restPart (Y ^ 2) n).IsRough Y).card) * Y ≤ N := by
    calc _ ≤ Y * (N / Y ^ 2) * Y := Nat.mul_le_mul_right _ hlt
      _ = N / Y ^ 2 * Y ^ 2 := by ring
      _ ≤ _ := Nat.div_mul_le_self N _
  exact_mod_cast hle


private lemma rough_recip_bound {N Y : ℕ} {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ≤ N ∧ d.IsRough Y) :
    (∑ d ∈ D, (d : ℝ)⁻¹) * harmonic Y ≤ harmonic (N * Y) := by
  have cop {m a : ℕ} (hm : m ∈ D) (ha : a ∈ Icc 1 Y) : m.Coprime a := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpa
    exact ((hD m hm).2.lt_of_prime_dvd hp hpm).not_ge
      ((Nat.le_of_dvd (mem_Icc.mp ha).1 hpa).trans (mem_Icc.mp ha).2)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [sum_mul_sum, ← sum_product']
  apply sum_le_sum_of_injOn (fun z : ℕ × ℕ => z.1 * z.2)
  · rintro ⟨m, a⟩ hma ⟨k, b⟩ hkb (he : m * a = k * b)
    obtain ⟨hm, ha⟩ := mem_product.mp hma
    obtain ⟨hk, hb⟩ := mem_product.mp hkb
    have hmk := (cop hm hb).dvd_of_dvd_mul_right
      (show m ∣ k * b by rw [← he]; exact dvd_mul_right _ _)
    have hkm := (cop hk ha).dvd_of_dvd_mul_right
      (show k ∣ m * a by rw [he]; exact dvd_mul_right _ _)
    obtain rfl := Nat.dvd_antisymm hmk hkm
    exact Prod.ext rfl (Nat.mul_left_cancel (hD m hm).2.pos he)
  · intro i hi
    obtain ⟨⟨m, a⟩, h, rfl⟩ := mem_image.mp hi
    obtain ⟨hm, ha⟩ := mem_product.mp h
    exact mem_Icc.mpr ⟨Nat.mul_pos (hD m hm).2.pos (mem_Icc.mp ha).1,
      Nat.mul_le_mul (hD m hm).1 (mem_Icc.mp ha).2⟩
  · intro z _
    simp [mul_comm]
  · intros
    positivity

private lemma rough_cost {N : ℕ} {D : Finset ℕ} {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1)
    (hN : 0 < N) (hlog : 1 ≤ log N)
    (hD : ∀ d ∈ D, d ≤ N ∧ d.IsRough ⌊(N : ℝ) ^ y⌋₊) :
    (∑ d ∈ D, (d : ℝ)⁻¹) ≤ 3 / y := by
  let Y := ⌊(N : ℝ) ^ y⌋₊
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY : 1 ≤ Y := Nat.floor_pos.mpr (Real.one_le_rpow hN' hy.le)
  have hY' : (Y : ℝ) ≤ N := (Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le hN' hy').trans (Real.rpow_one _).le)
  rw [le_div_iff₀ hy]
  apply le_of_mul_le_mul_right _ (show 0 < log N by linarith)
  rw [mul_assoc, ← Real.log_rpow (by positivity)]
  calc _ ≤ (∑ d ∈ D, (d : ℝ)⁻¹) * harmonic Y := by
          gcongr
          exact log_le_harmonic_floor _ (by positivity)
    _ ≤ harmonic (N * Y) := rough_recip_bound hD
    _ ≤ 1 + log (N * Y : ℕ) := harmonic_le_one_add_log _
    _ ≤ _ := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity)]
        linarith [log_le_log (by positivity) hY']

private lemma large_part_few {N Y : ℕ} {b y : ℝ} (hN : 1 < N) (hY : 0 < Y)
    (hY' : (Y : ℝ) ≤ (N : ℝ) ^ y) (hb : 0 < b) :
    (((Ioc 0 N).filter fun n => (N : ℝ) ^ (b / 2) ≤ smallPart (Y ^ 2) n).card : ℝ) ≤
      8 * y / b * N := by
  classical
  let S := (Ioc 0 N).filter fun n => (N : ℝ) ^ (b / 2) ≤ smallPart (Y ^ 2) n
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog := Real.log_pos hN'
  apply le_of_mul_le_mul_right _ (show 0 < b / 2 * log N by positivity)
  calc (S.card : ℝ) * (b / 2 * log N) = ∑ _ ∈ S, log ((N : ℝ) ^ (b / 2)) := by
          rw [Real.log_rpow hN0, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, log (smallPart (Y ^ 2) n) := by
          exact sum_le_sum fun n hn => log_le_log (by positivity) (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Ioc 0 N, log (smallPart (Y ^ 2) n) := by
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ =>
            log_nonneg (by exact_mod_cast part_pos (mem_Ioc.mp hn).1 (Y ^ 2))
    _ ≤ 2 * N * log ((Y ^ 2 : ℕ) : ℝ) := sum_small_log_le N (by positivity)
    _ ≤ 2 * N * log (((N : ℝ) ^ y) ^ 2) := by push_cast; gcongr
    _ = _ := by rw [Real.log_pow, Real.log_rpow hN0]; push_cast; field_simp; ring

private lemma small_part_few {N Y : ℕ} {a y η : ℝ} (hη : 0 < η) (hY : ⌊(N : ℝ) ^ y⌋₊ = Y)
    (hYN : Y ≤ N) (hw : 3 / η < ∑ p ∈ band N a y, (p : ℝ)⁻¹) :
    (((Ioc 0 N).filter fun n => (smallPart (Y ^ 2) n : ℝ) < (N : ℝ) ^ a).card : ℝ) ≤ η * N := by
  classical
  let S := (Ioc 0 N).filter fun n => (smallPart (Y ^ 2) n : ℝ) < (N : ℝ) ^ a
  have hcard : (band N a y).card ≤ N := (band_card (Subset.refl _)).trans (hY ▸ hYN)
  have hmiss (n) (hn : n ∈ S) (p) (hp : p ∈ band N a y) (hd : p ∣ n) : False := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    obtain ⟨hp', hl, hu⟩ := band_spec hp
    have hpY : p ≤ Y := hY ▸ Nat.le_floor hu
    have hv : p ≤ Y ^ 2 := hpY.trans (Nat.le_self_pow (by norm_num) _)
    have hpk : p ∣ smallPart (Y ^ 2) n := Nat.dvd_gcd hd <|
      dvd_lcm (f := id) (mem_Icc.mpr ⟨hp'.pos, hv⟩)
    exact hl.not_ge <| (show (p : ℝ) ≤ smallPart (Y ^ 2) n by
      exact_mod_cast Nat.le_of_dvd (part_pos (mem_Ioc.mp h1).1 _) hpk).trans h2.le
  have hf := few_avoiding_primes (fun p (hp : p ∈ band N a y) => (band_spec hp).1)
    hcard (filter_subset _ _) hmiss
  have h : (S.card : ℝ) * (3 / η) ≤ 3 * N :=
    (mul_le_mul_of_nonneg_left hw.le (by positivity)).trans hf
  rw [← mul_div_assoc, div_le_iff₀ hη] at h
  change (S.card : ℝ) ≤ _
  linarith

-- Uniqueness of an integer with many small divisors in an interval of length N.

private noncomputable def divCount (z : ℤ) (x : ℝ) : ℕ :=
  ((Ioc 0 ⌊x⌋₊).filter fun m : ℕ => (m : ℤ) ∣ z).card

private lemma absent_weight {N : ℕ} {a b ρ : ℝ} (hρ : 0 < ρ) (u : ℤ) (x : ℝ)
    (hx : (N : ℝ) ^ b ≤ x) (hx0 : 0 < x) (hu : ρ * x ≤ divCount u x) :
    ∑ p ∈ (band N a b).filter (fun p : ℕ => ¬(p : ℤ) ∣ u), (p : ℝ)⁻¹ ≤ 3 / ρ := by
  let P := (band N a b).filter fun p : ℕ => ¬(p : ℤ) ∣ u
  let S := (Ioc 0 ⌊x⌋₊).filter fun m : ℕ => (m : ℤ) ∣ u
  have hsub : P ⊆ band N a b := filter_subset _ _
  have hcard := (band_card hsub).trans (Nat.floor_mono hx)
  have h := few_avoiding_primes (P := P) (S := S) (fun p hp => (band_spec (hsub hp)).1)
    hcard (filter_subset _ _) fun n hn p hp hpn =>
      (mem_filter.mp hp).2 ((Int.natCast_dvd_natCast.mpr hpn).trans (mem_filter.mp hn).2)
  rw [le_div_iff₀ hρ]
  apply le_of_mul_le_mul_right _ hx0
  rw [mul_assoc, mul_comm _ (ρ * x)]
  have hpos : 0 ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_right hu hpos).trans
    (h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0.le) (by norm_num)))

private theorem close_rich_eq {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ (u v : ℤ) (x y : ℝ), (N : ℝ) ^ a ≤ x → (N : ℝ) ^ a ≤ y →
      (u - v).natAbs ≤ N → ρ * x ≤ divCount u x → ρ * y ≤ divCount v y → u = v := by
  obtain ⟨b, hb, _, hP⟩ := band_weight ha (3 / ρ + 3 / ρ + 1)
  have hlim := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hP, hlim.eventually (eventually_ge_atTop (1 / b)), eventually_gt_atTop 1]
    with N hP hsize hN
  intro u v x y hx hy huv hu hv
  by_contra hne
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hu' := absent_weight (a := b) hρ u x hx hx' hu
  have hv' := absent_weight (a := b) hρ v y hy hy' hv
  have hd := band_dvd_weight (b := a) hb hN (show 0 < (u - v).natAbs by omega) huv hsize
  apply hP.not_ge
  refine le_trans ?_ (add_le_add (add_le_add hu' hv') hd)
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : (p : ℤ) ∣ u
  · by_cases hq : (p : ℤ) ∣ v
    · simp [hp, hq, Int.natCast_dvd.mp (dvd_sub hp hq)]
    · simp only [hp, hq, not_false_eq_true, not_true_eq_false, ite_true, ite_false]
      split <;> linarith [show 0 ≤ (p : ℝ)⁻¹ by positivity]
  · simp only [hp, not_false_eq_true, ite_true]
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    split <;> split <;> linarith

-- A cover by sets of multiples of large divisors, with bounded reciprocal cost.

private theorem rich_blocks {c θ b : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ n ∈ A, θ * N < n) → 1 + c ≤ ∑ n ∈ A, (1 : ℝ) / n →
      ∃ B ⊆ A, ∃ D : Finset ℕ, 1 + c / 2 ≤ ∑ n ∈ B, (1 : ℝ) / n ∧
        (∀ d ∈ D, (N : ℝ) ^ (1 - b) < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d) ∧
        (∀ n ∈ B, ∃ d, d ∈ D ∧ d ∣ n) ∧
        ∑ d ∈ D, ρ * ((N : ℝ) / d) ≤ c * θ * N / 8 := by
  classical
  let η := c * θ / 8
  have hη : 0 < η := by unfold η; positivity
  let y := min 1 (η * b / 8)
  have hy : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hcost : 8 * y / b ≤ η := by
    rw [div_le_iff₀ hb]
    linarith [show y ≤ η * b / 8 from min_le_right _ _]
  obtain ⟨a, ha, _, hband⟩ := band_weight hy (3 / η)
  let ρ := η * y / 3
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨a, ρ, ha, hρ, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hy).comp hnat)
  have hr := (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).comp hnat
  filter_upwards [hband, eventually_gt_atTop 1,
    (tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop ⌈1 / η⌉₊), hr.eventually (eventually_gt_atTop (1 / θ))]
    with N hw hN hlog hY0 hθN
  intro A hA hlarge hsum
  let Y := ⌊(N : ℝ) ^ y⌋₊
  have hY0' : 1 / η ≤ (Y : ℝ) := Nat.ceil_le.mp hY0
  have hY : 0 < Y := by exact_mod_cast (show (0 : ℝ) < Y from lt_of_lt_of_le (by positivity) hY0')
  have hY' : (Y : ℝ) ≤ (N : ℝ) ^ y := Nat.floor_le (by positivity)
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hYN : Y ≤ N := by
    exact_mod_cast hY'.trans ((Real.rpow_le_rpow_of_exponent_le hN'.le hy1).trans
      (Real.rpow_one _).le)
  let I := Ioc 0 N
  let E₁ := I.filter fun n => (smallPart (Y ^ 2) n : ℝ) < (N : ℝ) ^ a
  let E₂ := I.filter fun n => (N : ℝ) ^ (b / 2) ≤ smallPart (Y ^ 2) n
  let E₃ := I.filter fun n => ¬(restPart (Y ^ 2) n).IsRough Y
  let E := E₁ ∪ E₂ ∪ E₃
  have he1 : (E₁.card : ℝ) ≤ η * N := small_part_few hη rfl hYN hw
  have he2 : (E₂.card : ℝ) ≤ η * N := (large_part_few hN hY hY' hb).trans
    (mul_le_mul_of_nonneg_right hcost hN0.le)
  have he3 : (E₃.card : ℝ) ≤ η * N := by
    refine (card_not_rough hY).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at hY0'
    nlinarith [mul_le_mul_of_nonneg_right hY0' hN0.le]
  have hE : (E.card : ℝ) ≤ 3 * η * N := by
    have h : E.card ≤ E₁.card + E₂.card + E₃.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hh : (E.card : ℝ) ≤ E₁.card + (E₂.card : ℝ) + E₃.card := by exact_mod_cast h
    linarith
  let B := A \ E
  let D := B.image (restPart (Y ^ 2))
  have hsub : B ⊆ A := sdiff_subset
  have hd (d : ℕ) (hd : d ∈ D) : d ≤ N ∧ d.IsRough Y ∧
      (N : ℝ) ^ (1 - b) < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
    obtain ⟨hnA, hnE⟩ := mem_sdiff.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp (hA hnA)
    have hnI : n ∈ I := mem_Ioc.mpr ⟨hn1, hnN⟩
    let k := smallPart (Y ^ 2) n
    let d := restPart (Y ^ 2) n
    have hdpos : (0 : ℝ) < d := by exact_mod_cast rest_pos hn1 (Y ^ 2)
    have hprod : (k : ℝ) * d = n := by exact_mod_cast part_mul (Y ^ 2) n
    have hk : (N : ℝ) ^ a ≤ k := not_lt.mp fun h => hnE (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hnI, h⟩)))
    have hk' : (k : ℝ) < (N : ℝ) ^ (b / 2) := not_le.mp fun h => hnE (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨hnI, h⟩)))
    refine ⟨(Nat.div_le_self _ _).trans hnN, by_contra fun h => hnE (mem_union_right _
      (mem_filter.mpr ⟨hnI, h⟩)), ?_, ?_⟩
    · have hθ' : 1 / θ < (N : ℝ) ^ (b / 2) := hθN
      rw [div_lt_iff₀ hθ] at hθ'
      have he : (N : ℝ) ^ (1 - b) * (N : ℝ) ^ (b / 2) * (N : ℝ) ^ (b / 2) = N := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, show 1 - b + b / 2 + b / 2 = 1 by ring,
          Real.rpow_one]
      have h1 := mul_lt_mul_of_pos_left hθ'
        (show 0 < (N : ℝ) ^ (1 - b) * (N : ℝ) ^ (b / 2) by positivity)
      rw [← mul_assoc, he, mul_one] at h1
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (N : ℝ) ^ (b / 2) by positivity)
      linarith [hlarge n hnA, mul_lt_mul_of_pos_right hk' hdpos]
    · rw [le_div_iff₀ hdpos]
      exact (mul_le_mul_of_nonneg_right hk hdpos.le).trans (hprod.le.trans (by exact_mod_cast hnN))
  refine ⟨B, hsub, D, ?_, fun d h => (hd d h).2.2, ?_, ?_⟩
  · have hloss : ∑ n ∈ A ∩ E, (1 : ℝ) / n ≤ c / 2 := by
      calc _ ≤ ∑ _ ∈ A ∩ E, 1 / (θ * N) := sum_le_sum fun n hn =>
                   one_div_le_one_div_of_le (by positivity) (hlarge n (mem_inter.mp hn).1).le
        _ ≤ (E.card : ℝ) * (1 / (θ * N)) := by
               rw [sum_const, nsmul_eq_mul]
               gcongr
               exact inter_subset_right
        _ ≤ 3 * η * N * (1 / (θ * N)) := by gcongr
        _ = 3 * c / 8 := by unfold η; field_simp
        _ ≤ c / 2 := by linarith
    have hsplit := sum_sdiff (show A ∩ E ⊆ A from inter_subset_left)
      (f := fun n : ℕ => (1 : ℝ) / n)
    rw [show A \ (A ∩ E) = B by ext n; simp [B]] at hsplit
    linarith
  · intro n hn
    exact ⟨_, mem_image_of_mem _ hn, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)⟩
  · have hm := rough_cost hy hy1 (by omega : 0 < N) hlog (D := D)
      (fun d h => ⟨(hd d h).1, (hd d h).2.1⟩)
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← mul_sum]
    calc _ ≤ ρ * N * (3 / y) := by gcongr
      _ = _ := by unfold ρ η; field_simp

private def Q (A : Finset ℕ) := A.lcm id

private lemma q_pos {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) : 0 < Q A :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hn => Nat.ne_of_gt (mem_Icc.mp (hA hn)).1)

private lemma q_dvd {A B : Finset ℕ} (hs : B ⊆ A) : Q B ∣ Q A :=
  lcm_dvd fun _ hn => dvd_lcm (hs hn)

private lemma log_q_le {N : ℕ} {A : Finset ℕ} {δ : ℝ}
    (hsmooth : ∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ (N : ℝ) ^ (1 - δ))
    (hA : A ⊆ Icc 1 N) : log (Q A) ≤ 7 * (N : ℝ) ^ (1 - δ) := by
  let L := ⌊(N : ℝ) ^ (1 - δ)⌋₊
  have hd : Q A ∣ Nat.lcmUpto L := by
    apply Finset.lcm_dvd
    intro n hn
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    rcases k with _ | k
    · simp
    have hpk : IsPrimePow (p ^ (k + 1)) := (isPrimePow_nat_iff _).mpr ⟨p, k + 1, hp, by omega, rfl⟩
    exact dvd_lcm (f := id) (mem_Icc.mpr ⟨pow_pos hp.pos _, Nat.le_floor (hsmooth n hn _ hpk hk)⟩)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  calc _ ≤ log (Nat.lcmUpto L) := log_le_log (by exact_mod_cast q_pos hA)
              (by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos L) hd)
    _ = Chebyshev.psi L := (Chebyshev.psi_eq_log_lcmUpto L).symm
    _ ≤ (log 4 + 4) * L := Chebyshev.psi_le_const_mul_self (by positivity)
    _ ≤ 7 * (N : ℝ) ^ (1 - δ) := by
          exact mul_le_mul (by linarith) (Nat.floor_le (by positivity)) (by positivity)
            (by norm_num)

private lemma trim_mass {N : ℕ} {A : Finset ℕ} {c θ : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hA : 1 + c / 2 ≤ ∑ n ∈ A, (1 : ℝ) / n) (hlarge : ∀ n ∈ A, θ * N < n)
    (hN : 4 ≤ θ * N) :
    ∃ S ⊆ A, 1 + c / 2 ≤ ∑ n ∈ S, (1 : ℝ) / n ∧ (∑ n ∈ S, (1 : ℝ) / n) ≤ 7 / 4 := by
  let F := A.powerset.filter fun S : Finset ℕ => 1 + c / 2 ≤ ∑ n ∈ S, (1 : ℝ) / n
  obtain ⟨S, hS, hmin⟩ := exists_min_image F Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A), hA⟩⟩
  obtain ⟨hs, hm⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  refine ⟨S, hs', hm, ?_⟩
  obtain ⟨n, hn⟩ := S.eq_empty_or_nonempty.resolve_left fun hz => by
    rw [hz, sum_empty] at hm
    linarith
  have hlt : ∑ m ∈ S.erase n, (1 : ℝ) / m < 1 + c / 2 := by
    by_contra! h
    exact (card_erase_lt_of_mem hn).not_ge (hmin (S.erase n) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hs'), h⟩))
  have hterm := one_div_le_one_div_of_le (show (0 : ℝ) < 4 by norm_num)
    (hN.trans (hlarge n (hs' hn)).le)
  rw [← add_sum_erase S _ hn]
  linarith

private def Good (K : ℝ) (h : ℤ) (n : ℕ) : Prop :=
  ∃ u : ℤ, (n : ℤ) ∣ u ∧ ((h - u).natAbs : ℝ) ≤ K

open Classical in
private noncomputable def misses (K : ℝ) (A : Finset ℕ) (h : ℤ) :=
  (A.filter fun n => ¬Good K h n).card

-- Each frequency h lies within K of a multiple of a divisor m of the period Q.
-- The index Q / m has logarithm at most the number of misses divided by L when L > 0.
private def Controlled (K L : ℝ) (A : Finset ℕ) : Prop :=
  ∀ h : ℤ, ∃ (m : ℕ) (u : ℤ), 0 < m ∧ m ∣ Q A ∧ (m : ℤ) ∣ u ∧
    ((h - u).natAbs : ℝ) ≤ K ∧ L * log ((Q A : ℝ) / m) ≤ misses K A h

private lemma near_unique {d : ℕ} {u v h : ℤ} {K : ℝ} (hd : 2 * K < d)
    (hu : (d : ℤ) ∣ u) (hv : (d : ℤ) ∣ v) (hu' : ((h - u).natAbs : ℝ) ≤ K)
    (hv' : ((h - v).natAbs : ℝ) ≤ K) : u = v := by
  by_contra hne
  have hle : d ≤ (h - u).natAbs + (h - v).natAbs := by
    have h₁ := Int.natAbs_le_of_dvd_ne_zero (dvd_sub hu hv) (sub_ne_zero.mpr hne)
    rw [Int.natAbs_natCast] at h₁
    omega
  have hle' : (d : ℝ) ≤ (h - u).natAbs + ((h - v).natAbs : ℝ) := by exact_mod_cast hle
  linarith

private lemma rich_fiber {N d : ℕ} {G : Finset ℕ} {K ρ : ℝ} {h : ℤ}
    (hG : G ⊆ Icc 1 N) (hgood : ∀ n ∈ G, Good K h n) (hdiv : ∀ n ∈ G, d ∣ n)
    (hd : 2 * K < d) (hd0 : 0 < d) (hρ : 0 < ρ) (hN : 0 < N)
    (hr : ρ * ((N : ℝ) / d) ≤ G.card) :
    ∃ u : ℤ, ((h - u).natAbs : ℝ) ≤ K ∧ ρ * ((N : ℝ) / d) ≤ divCount u (N / (d : ℝ)) ∧
      ∀ n ∈ G, (n : ℤ) ∣ u := by
  have hpos : 0 < G.card := by
    exact_mod_cast (show (0 : ℝ) < G.card from lt_of_lt_of_le (by positivity) hr)
  obtain ⟨t, ht⟩ := card_pos.mp hpos
  obtain ⟨u, hu, hu'⟩ := hgood t ht
  have hdvd (n) (hn : n ∈ G) : (n : ℤ) ∣ u := by
    obtain ⟨v, hv, hv'⟩ := hgood n hn
    rw [near_unique hd ((Int.natCast_dvd_natCast.mpr (hdiv t ht)).trans hu)
      ((Int.natCast_dvd_natCast.mpr (hdiv n hn)).trans hv) hu' hv']
    exact hv
  refine ⟨u, hu', hr.trans ?_, hdvd⟩
  apply Nat.cast_le.mpr
  unfold divCount
  apply card_le_card_of_injOn (fun n => n / d)
  · intro n hn
    have hdn := hdiv n hn
    have hn' := mem_Icc.mp (hG hn)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn'.1 hdn) hd0,
      Nat.le_floor (Nat.cast_div_le.trans (by gcongr; exact hn'.2))⟩,
      (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hdn)).trans (hdvd n hn)⟩
  · intro n hn t ht he
    exact (Nat.div_mul_cancel (hdiv n hn)).symm.trans
      ((congrArg (· * d) he).trans (Nat.div_mul_cancel (hdiv t ht)))

private def Covers (D A : Finset ℕ) : Prop := ∀ n ∈ A, ∃ d ∈ D, d ∣ n

private noncomputable def score (N : ℕ) (L ρ : ℝ) (A D : Finset ℕ) : ℝ :=
  (A.card : ℝ) - L * log (Q A) - ∑ d ∈ D, ρ * ((N : ℝ) / d)

private lemma control_from_blocks {N : ℕ} {K L ρ a : ℝ} {A D : Finset ℕ}
    (hN : 0 < N) (hK : 0 ≤ K) (hKN : 2 * K ≤ N) (hρ : 0 < ρ) (hA : A ⊆ Icc 1 N)
    (hD : ∀ d ∈ D, 2 * K < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d) (hcov : Covers D A)
    (hmax : ∀ S ⊆ A, ∀ T ⊆ D, Covers T S → score N L ρ S T ≤ score N L ρ A D)
    (hrigid : ∀ (u v : ℤ) (x y : ℝ), (N : ℝ) ^ a ≤ x → (N : ℝ) ^ a ≤ y →
      (u - v).natAbs ≤ N → ρ * x ≤ divCount u x → ρ * y ≤ divCount v y → u = v) :
    Controlled K L A := by
  classical
  intro h
  let G := A.filter (Good K h)
  let F (d : ℕ) := G.filter (d ∣ ·)
  let T := D.filter fun d : ℕ => ρ * ((N : ℝ) / d) ≤ (F d).card
  let S := T.biUnion F
  have hT : T ⊆ D := filter_subset _ _
  have hG : G ⊆ A := filter_subset _ _
  have hf (d) : F d ⊆ G := filter_subset _ _
  have hS : S ⊆ A := by
    intro n hn
    obtain ⟨d, _, h⟩ := mem_biUnion.mp hn
    exact hG (hf d h)
  have hcov' : Covers T S := by
    intro n hn
    obtain ⟨d, hd, h⟩ := mem_biUnion.mp hn
    exact ⟨d, hd, (mem_filter.mp h).2⟩
  have hlocal (d) (hd : d ∈ T) : ∃ u : ℤ, ((h - u).natAbs : ℝ) ≤ K ∧
      ρ * ((N : ℝ) / d) ≤ divCount u (N / (d : ℝ)) ∧ ∀ n ∈ F d, (n : ℤ) ∣ u := by
    have hd' := (hD d (hT hd)).1
    have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
    exact rich_fiber ((hf d).trans (hG.trans hA)) (fun n hn => (mem_filter.mp (hf d hn)).2)
      (fun _ hn => (mem_filter.mp hn).2) hd' hd0 hρ hN (mem_filter.mp hd).2
  have hcommon : ∃ u : ℤ, ((h - u).natAbs : ℝ) ≤ K ∧ ∀ n ∈ S, (n : ℤ) ∣ u := by
    rcases T.eq_empty_or_nonempty with ht | ⟨d, hd⟩
    · exact ⟨h, by simpa using hK, by simp [S, ht]⟩
    obtain ⟨u, hu, hu', _⟩ := hlocal d hd
    refine ⟨u, hu, fun n hn => ?_⟩
    obtain ⟨e, he, hn'⟩ := mem_biUnion.mp hn
    obtain ⟨v, hv, hv', hvd⟩ := hlocal e he
    have hdiff : (u - v).natAbs ≤ N := by
      have hle : ((h - u).natAbs : ℝ) + (h - v).natAbs ≤ N := by linarith
      have hle' : (h - u).natAbs + (h - v).natAbs ≤ N := by exact_mod_cast hle
      omega
    rw [hrigid u v _ _ (hD d (hT hd)).2 (hD e (hT he)).2 hdiff hu' hv']
    exact hvd n hn'
  obtain ⟨u, hu, hdvd⟩ := hcommon
  have hQu : Q S ∣ u.natAbs := Finset.lcm_dvd fun n hn => Int.natCast_dvd.mp (hdvd n hn)
  refine ⟨Q S, u, q_pos (hS.trans hA), q_dvd hS, Int.natCast_dvd.mpr hQu, hu, ?_⟩
  have hsub : G ⊆ S ∪ (D \ T).biUnion F := by
    intro n hn
    obtain ⟨d, hd, hdn⟩ := hcov n (hG hn)
    have hf' : n ∈ F d := mem_filter.mpr ⟨hn, hdn⟩
    by_cases ht : d ∈ T
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d, ht, hf'⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d, mem_sdiff.mpr ⟨hd, ht⟩, hf'⟩)
  have hloss : (G.card : ℝ) ≤ S.card + ∑ d ∈ D \ T, ρ * ((N : ℝ) / d) := by
    have hle : G.card ≤ S.card + ∑ d ∈ D \ T, (F d).card := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    calc (G.card : ℝ) ≤ S.card + ∑ d ∈ D \ T, ((F d).card : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by
        refine add_le_add le_rfl (sum_le_sum fun d hd => le_of_not_ge ?_)
        exact fun he => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1, he⟩)
  have hadd : (G.card : ℝ) + misses K A h = A.card := by
    unfold misses G
    exact_mod_cast card_filter_add_card_filter_not (s := A) (Good K h)
  have hm := hmax S hS T hT hcov'
  unfold score at hm
  rw [sum_sdiff_eq_sub hT] at hloss
  rw [Real.log_div (by exact_mod_cast (q_pos hA).ne') (by exact_mod_cast (q_pos (hS.trans hA)).ne')]
  linarith

private lemma controlled_subset {N : ℕ} {K L c θ ρ a : ℝ} {A D : Finset ℕ}
    (hN : 0 < N) (hK : 0 ≤ K) (hKN : 2 * K ≤ N) (hρ : 0 < ρ) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hA : A ⊆ Icc 1 N) (hlarge : ∀ n ∈ A, θ * N < n)
    (hD : ∀ d ∈ D, 2 * K < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d) (hcov : Covers D A)
    (hmass : 1 + c / 2 ≤ ∑ n ∈ A, (1 : ℝ) / n)
    (hq : L * log (Q A) ≤ c * θ * N / 8) (hcost : ∑ d ∈ D, ρ * ((N : ℝ) / d) ≤ c * θ * N / 8)
    (hrigid : ∀ (u v : ℤ) (x y : ℝ), (N : ℝ) ^ a ≤ x → (N : ℝ) ^ a ≤ y →
      (u - v).natAbs ≤ N → ρ * x ≤ divCount u x → ρ * y ≤ divCount v y → u = v) :
    ∃ B ⊆ A, 1 + c / 4 ≤ ∑ n ∈ B, (1 : ℝ) / n ∧ Controlled K L B := by
  classical
  let W := (A.powerset ×ˢ D.powerset).filter fun z => Covers z.2 z.1
  have hw : (A, D) ∈ W := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (Subset.refl _), mem_powerset.mpr (Subset.refl _)⟩, hcov⟩
  obtain ⟨⟨B, E⟩, hbe, hmax⟩ := exists_max_image W (fun z => score N L ρ z.1 z.2) ⟨_, hw⟩
  obtain ⟨hprod, hBE⟩ := mem_filter.mp hbe
  obtain ⟨hB, hE⟩ := mem_product.mp hprod
  have hB' : B ⊆ A := mem_powerset.mp hB
  have hE' : E ⊆ D := mem_powerset.mp hE
  refine ⟨B, hB', ?_, control_from_blocks hN hK hKN hρ (hB'.trans hA)
    (fun d hd => hD d (hE' hd)) hBE ?_ hrigid⟩
  · have h0 := log_nonneg (show (1 : ℝ) ≤ Q B by exact_mod_cast q_pos (hB'.trans hA))
    have h1 : 0 ≤ ∑ d ∈ E, ρ * ((N : ℝ) / d) := by positivity
    have hs := hmax (A, D) hw
    change score N L ρ A D ≤ score N L ρ B E at hs
    unfold score at hs
    have hloss : ((A \ B).card : ℝ) ≤ c * θ * N / 4 := by
      rw [card_sdiff_of_subset hB', Nat.cast_sub (card_le_card hB')]
      linarith [mul_nonneg hL h0]
    have hsmall : ∑ n ∈ A \ B, (1 : ℝ) / n ≤ c / 4 := by
      calc _ ≤ ∑ _ ∈ A \ B, 1 / (θ * N) := sum_le_sum fun n hn =>
             one_div_le_one_div_of_le (by positivity) (hlarge n (mem_sdiff.mp hn).1).le
        _ = ((A \ B).card : ℝ) * (1 / (θ * N)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ c * θ * N / 4 * (1 / (θ * N)) := by gcongr
        _ = c / 4 := by field_simp
    linarith [sum_sdiff hB' (f := fun n : ℕ => (1 : ℝ) / n)]
  · intro S hS T hT hc
    exact hmax (S, T) (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr (hS.trans hB'), mem_powerset.mpr (hT.trans hE')⟩, hc⟩)

-- Finite Fourier transform of the reciprocal sum of a Bernoulli subset.

private noncomputable def phase (x : ℝ) :=
  Complex.exp ((x : ℂ) * (2 * (π : ℂ) * Complex.I))

private lemma phase_trig (x : ℝ) :
    phase x = Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  congr 1
  push_cast
  ring

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

private lemma phase_int (z : ℤ) : phase z = 1 := by
  simp [phase]

private lemma phase_eq_one {x : ℝ} (h : phase x = 1) : ∃ z : ℤ, x = z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  exact mul_right_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero) hz

private lemma phase_nat_mul (n : ℕ) (x : ℝ) : phase (n * x) = phase x ^ n := by
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private lemma phase_sum (S : Finset ℕ) (f : ℕ → ℝ) :
    phase (∑ n ∈ S, f n) = ∏ n ∈ S, phase (f n) := by
  simp only [phase, Complex.ofReal_sum, sum_mul, Complex.exp_sum]

private noncomputable def coin (p x : ℝ) := (p : ℂ) * phase x + ((1 - p : ℝ) : ℂ)
private noncomputable def wave (A : Finset ℕ) (p : ℝ) (h : ℤ) :=
  ∏ n ∈ A, coin p ((h : ℝ) / n)

private lemma phase_periodic (x : ℝ) (k : ℤ) : phase (x - k) = phase x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, phase_add, phase_int, mul_one]

private lemma wave_zero (A : Finset ℕ) (p : ℝ) : wave A p 0 = 1 := by
  apply prod_eq_one
  intro n _
  simp [coin, phase]

private lemma wave_shift {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (p : ℝ) (h : ℤ)
    {u : ℤ} (hu : (Q A : ℤ) ∣ u) : wave A p h = wave A p (h - u) := by
  refine prod_congr rfl fun n hn => ?_
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp (hA hn)).1
  have hnu : (n : ℤ) ∣ u := (Int.natCast_dvd_natCast.mpr (show n ∣ Q A from
    dvd_lcm (f := id) hn)).trans hu
  obtain ⟨k, hk⟩ := hnu
  have he : ((↑(h - u) : ℝ) / n) = (h : ℝ) / n - k := by
    rw [hk]; push_cast; field_simp
  rw [he, coin, coin, phase_periodic]

private lemma phase_full {A S : Finset ℕ} (hS : S ⊆ A) {N : ℕ} (hA : A ⊆ Icc 1 N) :
    phase (∑ n ∈ S, (1 : ℝ) / n) ^ Q A = 1 := by
  rw [← phase_nat_mul, mul_sum, phase_sum]
  refine prod_eq_one fun n hn => ?_
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp (hA (hS hn))).1
  obtain ⟨k, hk⟩ := (show n ∣ Q A from dvd_lcm (f := id) (hS hn))
  rw [hk, Nat.cast_mul, show (n : ℝ) * k * (1 / n) = ((k : ℤ) : ℝ) by
    push_cast; field_simp, phase_int]

private lemma phase_nontrivial {A S : Finset ℕ} (hS : S ⊆ A) {N : ℕ} (hA : A ⊆ Icc 1 N)
    (hS0 : S ≠ ∅) (hm : ∑ n ∈ A, (1 : ℝ) / n ≤ 7 / 4)
    (hfree : ∀ T ⊆ A, ∑ n ∈ T, (1 : ℚ) / n ≠ 1) :
    phase (∑ n ∈ S, (1 : ℝ) / n) ≠ 1 := by
  intro he
  obtain ⟨z, hz⟩ := phase_eq_one he
  have hz1 : 0 < (z : ℝ) := by
    rw [← hz]
    exact sum_pos (fun n hn => one_div_pos.mpr (by exact_mod_cast (mem_Icc.mp (hA (hS hn))).1))
      (nonempty_iff_ne_empty.mpr hS0)
  have hz2 : (z : ℝ) < 2 := by
    rw [← hz]
    exact (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity).trans_lt
      (hm.trans_lt (by norm_num))
  have h1 : 0 < z := by exact_mod_cast hz1
  have h2 : z < 2 := by exact_mod_cast hz2
  rw [show z = 1 by omega, Int.cast_one] at hz
  apply hfree S hS
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact hz

private lemma sum_wave_free {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    (hm : ∑ n ∈ A, (1 : ℝ) / n ≤ 7 / 4) (p : ℝ)
    (hfree : ∀ T ⊆ A, ∑ n ∈ T, (1 : ℚ) / n ≠ 1) :
    (∑ h ∈ range (Q A), (wave A p h).re) = Q A * (1 - p) ^ A.card := by
  have hex (h : ℕ) : wave A p h = ∑ S ∈ A.powerset,
      ((p : ℂ) ^ S.card * ((1 - p : ℝ) : ℂ) ^ (A \ S).card) *
        phase (∑ n ∈ S, (1 : ℝ) / n) ^ h := by
    unfold wave coin
    rw [prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, ← phase_nat_mul, mul_sum, phase_sum]
    simp only [Int.cast_natCast, mul_one_div]
    ring
  rw [← Complex.re_sum]
  simp_rw [hex]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single ∅]
  · simp [phase, mul_comm, ← Complex.ofReal_one, -Complex.ofReal_sub, ← Complex.ofReal_pow]
  · intro S hS hne
    rw [geom_sum_eq (phase_nontrivial (mem_powerset.mp hS) hA hne hm hfree),
      phase_full (mem_powerset.mp hS) hA, sub_self, zero_div, mul_zero]
  · simp

private lemma coin_norm {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : |x| ≤ 1 / 2) :
    ‖coin p x‖ ≤ exp (-(p * (1 - p) * x ^ 2)) := by
  have hc : cos (2 * π * x) ≤ 1 - 8 * x ^ 2 := by
    have hx' : |2 * π * x| ≤ π := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      nlinarith [Real.pi_pos]
    have h := Real.cos_le_one_sub_mul_cos_sq hx'
    have he : 2 / π ^ 2 * (2 * π * x) ^ 2 = 8 * x ^ 2 := by field_simp; ring
    rwa [he] at h
  have hid : ‖coin p x‖ ^ 2 = 1 + 2 * p * (1 - p) * (cos (2 * π * x) - 1) := by
    rw [Complex.sq_norm, Complex.normSq_apply, coin, phase_trig]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero, add_zero]
    linear_combination p ^ 2 * Real.sin_sq_add_cos_sq (2 * π * x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [hid, ← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hnon : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc hnon, mul_nonneg hnon (sq_nonneg x)]

private lemma coin_small {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : ‖coin p x‖ ≤ 1 := by
  unfold coin
  rw [phase_trig]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (by linarith)]
  linarith

private lemma abs_int (t : ℤ) : ((t.natAbs : ℕ) : ℝ) = |(t : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs t)

private lemma coin_miss {p K : ℝ} {h : ℤ} {n N : ℕ} (hn : n ∈ Icc 1 N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hK : 0 ≤ K) (hbad : ¬Good K h n) :
    ‖coin p (h / (n : ℝ))‖ ≤ exp (-(p * (1 - p) * (K / N) ^ 2)) := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let k := round ((h : ℝ) / n)
  have hdist : K < |(h : ℝ) - n * (k : ℝ)| := by
    have hh := lt_of_not_ge fun hv => hbad ⟨(n : ℤ) * k, dvd_mul_right _ _, hv⟩
    rw [abs_int] at hh
    push_cast at hh
    exact hh
  have hlow : K / N ≤ |(h : ℝ) / n - k| := by
    rw [show (h : ℝ) / n - k = (h - n * (k : ℝ)) / n by field_simp, abs_div, abs_of_pos hn0]
    exact (div_le_div_of_nonneg_left hK hn0 (by exact_mod_cast hnN)).trans
      (div_le_div_of_nonneg_right hdist.le hn0.le)
  have h := coin_norm hp hp' (abs_sub_round ((h : ℝ) / n))
  unfold coin at h ⊢
  rw [phase_periodic] at h
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hp (by linarith)))))
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hlow 2

private lemma wave_misses {A : Finset ℕ} {N : ℕ} {K p : ℝ} (hA : A ⊆ Icc 1 N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hK : 0 ≤ K) (h : ℤ) :
    ‖wave A p h‖ ≤ exp (-(p * (1 - p) * (K / N) ^ 2 * misses K A h)) := by
  classical
  rw [wave, norm_prod, misses, ← neg_mul, mul_comm, Real.exp_nat_mul, ← prod_const]
  let f (n : ℕ) := ‖coin p (h / (n : ℝ))‖
  rw [← prod_filter_mul_prod_filter_not (s := A) (fun n => ¬Good K h n) f]
  refine mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _) ?_ |>.trans ?_
  · exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => coin_small hp hp')
  · exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn =>
      coin_miss (hA (mem_filter.mp hn).1) hp hp' hK (mem_filter.mp hn).2

private lemma wave_tail {A : Finset ℕ} {N : ℕ} {p T : ℝ} {t : ℤ} (hA : A ⊆ Icc 1 N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hT : 0 ≤ T) (ht : T ≤ (t.natAbs : ℝ))
    (hsmall : ∀ n ∈ A, 2 * (t.natAbs : ℝ) ≤ n) :
    ‖wave A p t‖ ≤ exp (-(p * (1 - p) * (T / N) ^ 2 * A.card)) := by
  rw [wave, norm_prod, ← neg_mul, mul_comm, Real.exp_nat_mul, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => ?_
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp (hA hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have he : |(t : ℝ) / n| = (t.natAbs : ℝ) / n := by rw [abs_div, abs_of_pos hn0, abs_int]
  have hdist : T / N ≤ |(t : ℝ) / n| := he ▸
    (div_le_div_of_nonneg_left hT hn0 (by exact_mod_cast hnN)).trans
      (div_le_div_of_nonneg_right ht hn0.le)
  have hs : |(t : ℝ) / n| ≤ 1 / 2 := by rw [he, div_le_iff₀ hn0]; linarith [hsmall n hn]
  refine (coin_norm hp hp' hs).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp (by linarith)))))
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hdist 2

-- Nonnegative real part at frequencies close to a multiple of Q.

private lemma prod_re_nonneg {A : Finset ℕ} {z : ℕ → ℂ} {r : ℝ}
    (h : ∀ n ∈ A, ‖z n - (‖z n‖ : ℂ)‖ ≤ r * ‖z n‖) (hsize : A.card * r ≤ 1) :
    0 ≤ (∏ n ∈ A, z n).re := by
  have hbound (S : Finset ℕ) (hS : S ⊆ A) :
      ‖(∏ n ∈ S, z n) - (‖∏ n ∈ S, z n‖ : ℂ)‖ ≤ S.card * r * ‖∏ n ∈ S, z n‖ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have h1 := h a (hS (mem_insert_self a S))
      have h2 := ih ((subset_insert _ _).trans hS)
      rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, norm_mul,
        Complex.ofReal_mul]
      set w := ∏ n ∈ S, z n
      rw [show z a * w - (‖z a‖ : ℂ) * (‖w‖ : ℂ) =
        (z a - (‖z a‖ : ℂ)) * w + (‖z a‖ : ℂ) * (w - (‖w‖ : ℂ)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
      have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z a))
      linarith
  let w := ∏ n ∈ A, z n
  have he : ‖w - (‖w‖ : ℂ)‖ ≤ ‖w‖ := (hbound A (Subset.refl _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hsize)
  have hre := (Complex.abs_re_le_norm (w - (‖w‖ : ℂ))).trans he
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
  change 0 ≤ w.re
  linarith

private noncomputable def centered (p x : ℝ) :=
  (p : ℂ) * phase ((1 - p) * x) + ((1 - p : ℝ) : ℂ) * phase (-p * x)

private lemma centered_prod {A : Finset ℕ} {p : ℝ} (hmean : p * (∑ n ∈ A, (1 : ℝ) / n) = 1)
    (t : ℤ) : (∏ n ∈ A, centered p (t / (n : ℝ))) = wave A p t := by
  have h (x : ℝ) : centered p x = phase (-p * x) * coin p x := by
    unfold centered coin
    rw [show (1 - p) * x = -p * x + x by ring, phase_add]
    ring
  simp_rw [h]
  rw [prod_mul_distrib, ← phase_sum]
  have ht : ∑ n ∈ A, -p * (t / (n : ℝ)) = ((-t : ℤ) : ℝ) := by
    calc _ = -(t : ℝ) * (p * ∑ n ∈ A, (1 : ℝ) / n) := by
               rw [mul_sum, mul_sum]
               exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hmean, mul_one, Int.cast_neg]
  rw [ht, phase_int, one_mul]
  rfl

private lemma centered_bounds {p x e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : |2 * π * x| ≤ e) (he : e ≤ 1) :
    1 / 2 ≤ (centered p x).re ∧ |(centered p x).im| ≤ e ^ 3 / 6 := by
  let u := 2 * π * ((1 - p) * x)
  let v := 2 * π * (-p * x)
  have hp0 : 0 ≤ 1 - p := by linarith
  have he0 := (abs_nonneg _).trans hx
  have hu : |u| ≤ e := by
    rw [show u = (1 - p) * (2 * π * x) by unfold u; ring, abs_mul, abs_of_nonneg hp0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hx
  have hv : |v| ≤ e := by
    rw [show v = -p * (2 * π * x) by unfold v; ring, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans hx
  have hcos (z : ℝ) (hz : |z| ≤ e) : 1 / 2 ≤ cos z := by
    have hzz := pow_le_pow_left₀ (abs_nonneg _) (hz.trans he) 2
    rw [sq_abs] at hzz
    linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  have hsin (z : ℝ) (hz : |z| ≤ e) : |z - sin z| ≤ e ^ 3 / 6 :=
    (Real.abs_sub_sin_le _).trans (by gcongr)
  rw [centered, phase_trig, phase_trig]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, add_zero]
  change 1 / 2 ≤ p * cos u + (1 - p) * cos v ∧ |p * sin u + (1 - p) * sin v| ≤ e ^ 3 / 6
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hcos u hu) hp, mul_le_mul_of_nonneg_left (hcos v hv) hp0]
  · have hzero : p * u + (1 - p) * v = 0 := by unfold u v; ring
    rw [show p * sin u + (1 - p) * sin v = -(p * (u - sin u) + (1 - p) * (v - sin v)) by
      linarith, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hp0]
    linarith [mul_le_mul_of_nonneg_left (hsin u hu) hp, mul_le_mul_of_nonneg_left (hsin v hv) hp0]

private lemma centered_error {p x e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : |2 * π * x| ≤ e) (he : e ≤ 1) :
    ‖centered p x - (‖centered p x‖ : ℂ)‖ ≤ e ^ 3 * ‖centered p x‖ := by
  obtain ⟨hr, hi⟩ := centered_bounds hp hp' hx he
  set z := centered p x
  have hz := Complex.re_le_norm z
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at hn
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hz)]
  have he0 := (abs_nonneg _).trans hx
  nlinarith [mul_le_mul_of_nonneg_left (hr.trans hz) (show 0 ≤ e ^ 3 by positivity)]

private lemma major_nonnegative {A : Finset ℕ} {N : ℕ} {θ p T : ℝ} {t : ℤ}
    (hA : A ⊆ Icc 1 N) (hθ : 0 < θ) (hN : 0 < N) (hlarge : ∀ n ∈ A, θ * N < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hmean : p * (∑ n ∈ A, (1 : ℝ) / n) = 1)
    (ht : (t.natAbs : ℝ) ≤ T) (hsmall : 2 * π * T / (θ * N) ≤ 1)
    (hcube : N * (2 * π * T / (θ * N)) ^ 3 ≤ 1) : 0 ≤ (wave A p t).re := by
  have hT : 0 ≤ T := (Nat.cast_nonneg _).trans ht
  have hcard : A.card ≤ N := (card_le_card hA).trans (by simp)
  rw [← centered_prod hmean]
  refine prod_re_nonneg (r := (2 * π * T / (θ * N)) ^ 3) (fun n hn => ?_)
    (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)) hcube)
  refine centered_error hp hp' ?_ hsmall
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_int, ← mul_div_assoc]
  gcongr
  exact (hlarge n hn).le

-- Frequency codes: divisor index, offset and quotient, the latter two translated by N.

private def codes (N q : ℕ) :=
  (Icc 1 q).sigma (fun j => range (2 * N + 1) ×ˢ range (2 * N + j + 1))

private def decode (N q : ℕ) (z : Σ _ : ℕ, ℕ × ℕ) : ℤ :=
  ((z.2.1 : ℤ) - N) + ((q / z.1 : ℕ) : ℤ) * ((z.2.2 : ℤ) - N)

private lemma encode_frequency {N q h m : ℕ} {u : ℤ} (hq : h < q) (hm : 0 < m)
    (hd : m ∣ q) (hu : (m : ℤ) ∣ u) (ht : ((h : ℤ) - u).natAbs ≤ N) :
    ∃ z ∈ codes N q, decode N q z = h ∧ z.1 = q / m := by
  let j := q / m
  have hjm : j * m = q := Nat.div_mul_cancel hd
  have hj : j ∈ Icc 1 q := mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm, Nat.div_le_self _ _⟩
  obtain ⟨k, hk⟩ := hu
  let t := (h : ℤ) - u
  have ht1 : -(N : ℤ) ≤ t := by unfold t; omega
  have ht2 : t ≤ N := by unfold t; omega
  have hmk : (m : ℤ) * k = h - t := by unfold t; omega
  have hjm' : (m : ℤ) * j = q := by exact_mod_cast (mul_comm m j).trans hjm
  have hm' : (1 : ℤ) ≤ m := by omega
  have hmN := mul_le_mul_of_nonneg_right hm' (Int.natCast_nonneg N)
  have hk1 : -(N : ℤ) ≤ k := by apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < m); linarith
  have hk2 : k ≤ (N : ℤ) + j := by
    apply le_of_mul_le_mul_left _ (by omega : (0 : ℤ) < m)
    linarith [show (h : ℤ) < q by omega]
  refine ⟨⟨j, (t + N).toNat, (k + N).toNat⟩, mem_sigma.mpr ⟨hj,
    mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩⟩, ?_, rfl⟩
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have he : q / j = m := by rw [← hjm, Nat.mul_div_cancel_left _ hj']
  simp only [decode, he, Int.toNat_of_nonneg (show 0 ≤ t + N by omega),
    Int.toNat_of_nonneg (show 0 ≤ k + N by omega), add_sub_cancel_right]
  omega

private lemma codes_weight {N q : ℕ} (hN : 100 ≤ N) (hq : log q ≤ 7 * N) :
    ∑ z ∈ codes N q, 1 / ((N : ℝ) ^ 5 * (z.1 : ℝ) ^ 2) ≤ 1 / 4 := by
  have hn : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : 0 < (N : ℝ) := by linarith
  have hhar : ∑ i ∈ Icc 1 q, (1 : ℝ) / i ≤ 8 * N := by
    have hh := harmonic_le_one_add_log q
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    simp only [one_div]
    linarith
  unfold codes
  rw [sum_sigma]
  calc _ ≤ ∑ j ∈ Icc 1 q, 12 / (N : ℝ) ^ 3 * (1 / j) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
        have hj0 : (0 : ℝ) < j := by linarith
        simp only [sum_const, nsmul_eq_mul, card_product, card_range]
        push_cast
        calc _ ≤ (3 * (N : ℝ)) * (4 * N * j) * (1 / ((N : ℝ) ^ 5 * (j : ℝ) ^ 2)) := by
                have h₁ : 2 * (N : ℝ) + 1 ≤ 3 * N := by linarith
                have h₂ : 2 * (N : ℝ) + j + 1 ≤ 4 * N * j := by nlinarith
                gcongr
          _ = _ := by field_simp; norm_num
    _ = 12 / (N : ℝ) ^ 3 * ∑ j ∈ Icc 1 q, (1 : ℝ) / j := by rw [mul_sum]
    _ ≤ 12 / (N : ℝ) ^ 3 * (8 * N) := by gcongr
    _ = 96 / (N : ℝ) ^ 2 := by field_simp; norm_num
    _ ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma mass_from_codes {N q : ℕ} {f : ℕ → ℝ} (hN : 100 ≤ N) (hq0 : 0 < q)
    (hq : log q ≤ 7 * N) (hf : f 0 = 1)
    (h : ∀ i < q, ∃ z ∈ codes N q, decode N q z = i ∧ -f i ≤ 1 / ((N : ℝ) ^ 5 * (z.1 : ℝ) ^ 2)) :
    3 / 4 ≤ ∑ i ∈ range q, f i := by
  classical
  let S := (range q).erase 0
  have h' (i) (hi : i ∈ S) := h i (mem_range.mp (mem_erase.mp hi).2)
  choose! g hg hdecode hbound using h'
  have hinj : Set.InjOn g S := by
    intro i hi j hj he
    have he' := (hdecode i hi).symm.trans ((congrArg (decode N q) he).trans (hdecode j hj))
    exact_mod_cast he'
  have ht : S.image g ⊆ codes N q := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hg i hi
  have hle : ∑ i ∈ S, -f i ≤ 1 / 4 := (sum_le_sum_of_injOn g hinj ht hbound
    (fun _ _ _ => by positivity)).trans (codes_weight hN hq)
  rw [sum_neg_distrib] at hle
  rw [← add_sum_erase _ _ (mem_range.mpr hq0), hf]
  unfold S at hle
  linarith

private lemma neg_re_of_decay {w : ℂ} {N j : ℕ} {D : ℝ} (hN : 0 < N) (hj : 0 < j)
    (hw : ‖w‖ ≤ exp (-D)) (hd : 5 * log N + 2 * log j ≤ D) :
    -w.re ≤ 1 / ((N : ℝ) ^ 5 * (j : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < N := by positivity
  have hj' : (0 : ℝ) < j := by positivity
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm w).trans (hw.trans ?_))
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact hd

private lemma minor_bound {N j : ℕ} {A : Finset ℕ} {K L p : ℝ} {h : ℤ}
    (hA : A ⊆ Icc 1 N) (hN : 1 ≤ N) (hj : 2 ≤ j) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hK : 0 ≤ K) (hm : L * log j ≤ misses K A h)
    (hminor : 12 * log N + 2 ≤ p * (1 - p) * (K / N) ^ 2 * L) :
    -(wave A p h).re ≤ 1 / ((N : ℝ) ^ 5 * (j : ℝ) ^ 2) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogj : 1 / 2 ≤ log j := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hj']
  have hlogN := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  refine neg_re_of_decay hN (by omega) (wave_misses hA hp hp' hK h) ?_
  calc _ ≤ (12 * log N + 2) * log j := by nlinarith
    _ ≤ (p * (1 - p) * (K / N) ^ 2 * L) * log j :=
      mul_le_mul_of_nonneg_right hminor (by linarith)
    _ ≤ _ := by
      rw [mul_assoc _ L]
      exact mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg hp (by linarith)) (sq_nonneg _))

private lemma spectral_lower {N : ℕ} {A : Finset ℕ} {K L p θ T : ℝ}
    (hA : A ⊆ Icc 1 N) (hN : 100 ≤ N) (hθ : 0 < θ) (hlarge : ∀ n ∈ A, θ * N < n)
    (hQ : log (Q A) ≤ 7 * N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hmean : p * (∑ n ∈ A, (1 : ℝ) / n) = 1) (hctrl : Controlled K L A)
    (hK : 0 ≤ K) (hKN : K ≤ N) (hθK : 2 * K ≤ θ * N) (hT : 0 ≤ T)
    (hminor : 12 * log N + 2 ≤ p * (1 - p) * (K / N) ^ 2 * L)
    (htail : 5 * log N ≤ p * (1 - p) * (T / N) ^ 2 * A.card)
    (hsmall : 2 * π * T / (θ * N) ≤ 1) (hcube : N * (2 * π * T / (θ * N)) ^ 3 ≤ 1) :
    3 / 4 ≤ ∑ h ∈ range (Q A), (wave A p h).re := by
  have hN0 : 0 < N := by omega
  refine mass_from_codes hN (q_pos hA) hQ (f := fun h : ℕ => (wave A p h).re)
    (by simp [wave_zero]) ?_
  intro i hi
  obtain ⟨m, u, hm, hd, hu, ht, hm'⟩ := hctrl i
  have htN : ((i : ℤ) - u).natAbs ≤ N := by exact_mod_cast ht.trans hKN
  obtain ⟨z, hz, hdecode, hj⟩ := encode_frequency hi hm hd hu htN
  refine ⟨z, hz, hdecode, ?_⟩
  have he : (z.1 : ℝ) = (Q A : ℝ) / m := by rw [hj, Nat.cast_div hd (by positivity)]
  by_cases h2 : 2 ≤ z.1
  · exact minor_bound hA (by omega) h2 hp hp' hK (by rw [he]; exact hm') hminor
  have hj1 : z.1 = 1 := by
    have := (mem_Icc.mp (mem_sigma.mp hz).1).1
    omega
  have hmq : m = Q A := by
    have hmj : z.1 * m = Q A := by rw [hj, Nat.div_mul_cancel hd]
    rwa [hj1, one_mul] at hmj
  rw [wave_shift hA p i (hmq ▸ hu : (Q A : ℤ) ∣ u)]
  rcases le_total (((i : ℤ) - u).natAbs : ℝ) T with hle | hle
  · exact (neg_nonpos.mpr (major_nonnegative hA hθ hN0 hlarge hp hp' hmean hle hsmall hcube)).trans
      (by positivity)
  · exact neg_re_of_decay hN0 (by omega) (wave_tail hA hp hp' hT hle (fun n hn =>
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)).trans
        (hθK.trans (hlarge n hn).le))) (by simpa [hj1] using htail)

private lemma empty_mass {N : ℕ} {A : Finset ℕ} {θ p : ℝ} (hA : A ⊆ Icc 1 N)
    (hQ : log (Q A) ≤ θ * N / 4) (hsize : θ * N ≤ A.card) (hN : 4 ≤ θ * N)
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) :
    (Q A : ℝ) * (1 - p) ^ A.card ≤ 1 / 2 := by
  have hq : (0 : ℝ) < Q A := by exact_mod_cast q_pos hA
  have hone : 1 - p ≤ exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2))]
  calc _ ≤ (Q A : ℝ) * exp (-(1 / 2)) ^ A.card := by gcongr
    _ = exp (log (Q A) + A.card * (-(1 / 2))) := by
      rw [Real.exp_add, Real.exp_log hq, Real.exp_nat_mul]
    _ ≤ exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

private lemma spectral_contradiction {N : ℕ} {A : Finset ℕ} {K L θ T c : ℝ}
    (hA : A ⊆ Icc 1 N) (hN : 100 ≤ N) (hθ : 0 < θ) (hlarge : ∀ n ∈ A, θ * N < n)
    (hQ : log (Q A) ≤ 7 * N) (hQ' : log (Q A) ≤ θ * N / 4) (hNθ : 4 ≤ θ * N)
    (hc : 0 < c) (hm : 1 + c ≤ ∑ n ∈ A, (1 : ℝ) / n) (hm' : ∑ n ∈ A, (1 : ℝ) / n ≤ 7 / 4)
    (hctrl : Controlled K L A) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hKN : K ≤ N) (hθK : 2 * K ≤ θ * N) (hT : 0 ≤ T)
    (hminor : 12 * log N + 2 ≤ c / 4 * (K / N) ^ 2 * L)
    (htail : 5 * log N ≤ c / 4 * (T / N) ^ 2 * (θ * N))
    (hsmall : 2 * π * T / (θ * N) ≤ 1) (hcube : N * (2 * π * T / (θ * N)) ^ 3 ≤ 1) :
    ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  let R := ∑ n ∈ A, (1 : ℝ) / n
  let p : ℝ := 1 / R
  have hR : 1 + c ≤ R := hm
  have hR' : R ≤ 7 / 4 := hm'
  have hR0 : 0 < R := by linarith
  have hp : 1 / 2 ≤ p := one_div_le_one_div_of_le hR0 (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have hp' : p ≤ 1 := by unfold p; rw [div_le_iff₀ hR0]; linarith
  have hmean : p * R = 1 := one_div_mul_cancel hR0.ne'
  have hvar : c / 4 ≤ p * (1 - p) := by
    have h : c / 2 ≤ 1 - p := by nlinarith [mul_le_mul_of_nonneg_left hR hp0]
    nlinarith
  have hsize : θ * N ≤ A.card := by
    have hle : R ≤ ∑ _ ∈ A, 1 / (θ * N) := sum_le_sum fun n hn =>
      one_div_le_one_div_of_le (by linarith) (hlarge n hn).le
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ (by linarith)] at hle
    nlinarith [show 0 ≤ θ * N by linarith]
  have hm1 := hminor.trans (show c / 4 * (K / N) ^ 2 * L ≤ p * (1 - p) * (K / N) ^ 2 * L by
    gcongr)
  have ht1 := htail.trans (show c / 4 * (T / N) ^ 2 * (θ * N) ≤
      p * (1 - p) * (T / N) ^ 2 * A.card by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hvar (sq_nonneg _)) hsize (by positivity)
      (mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)))
  have hlow := spectral_lower hA hN hθ hlarge hQ hp0 hp' hmean hctrl hK hKN hθK hT hm1 ht1
    hsmall hcube
  by_contra! hfree
  rw [sum_wave_free hA hm' p hfree] at hlow
  linarith [empty_mass hA hQ' hsize hNθ hp hp']

private lemma log_power_eventually {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, log x ≤ a * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound ha, eventually_ge_atTop 1] with x hx h1
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ x by linarith) r)] using hx

private lemma minor_size {b c δ : ℝ} (hc : 0 < c) (hb : 0 < b) (hbd : 8 * b < δ) :
    ∀ᶠ x : ℝ in atTop,
      12 * log x + 2 ≤ c / 4 * (x ^ (1 - b) / 4 / x) ^ 2 * x ^ (δ / 2) := by
  filter_upwards [log_power_eventually (show 0 < c / (64 * 14) by positivity)
    (show 0 < δ / 2 - 2 * b by linarith), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with x hlog h1 hx
  have he : x ^ (1 - b) / 4 / x = x ^ (-b) / 4 := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    field_simp
  rw [he, div_pow, show (x ^ (-b)) ^ 2 = x ^ (-b + -b) by rw [Real.rpow_add hx, sq]]
  have h₁ : x ^ (δ / 2 - 2 * b) = x ^ (-b + -b) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [h₁] at hlog
  linarith

private lemma tail_size {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      5 * log x ≤ c / 4 * (x ^ (3 / 5 : ℝ) / x) ^ 2 * (θ * x) := by
  filter_upwards [log_power_eventually (show 0 < c * θ / 20 by positivity)
    (show (0 : ℝ) < 1 / 5 by norm_num), eventually_gt_atTop 0] with x hlog hx
  have h₁ : x ^ (1 / 5 : ℝ) = (x ^ (3 / 5 : ℝ) / x) ^ 2 * x := by
    rw [show x ^ (3 / 5 : ℝ) / x = x ^ ((3 / 5 : ℝ) - 1) by
          rw [Real.rpow_sub hx, Real.rpow_one], sq, ← Real.rpow_add hx,
        show (1 / 5 : ℝ) = (3 / 5 - 1) + (3 / 5 - 1) + 1 by norm_num,
        Real.rpow_add hx _ 1, Real.rpow_one]
  rw [h₁] at hlog
  linarith

private lemma center_size {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, 2 * π * x ^ (3 / 5 : ℝ) / (θ * x) ≤ 1 ∧
      x * (2 * π * x ^ (3 / 5 : ℝ) / (θ * x)) ^ 3 ≤ 1 := by
  let d := 2 * π / θ
  have h₁ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).const_mul d
  have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).const_mul (d ^ 3)
  filter_upwards [(tendsto_order.mp h₁).2 1 (by simp), (tendsto_order.mp h₂).2 1 (by simp),
    eventually_gt_atTop 0] with x h1 h2 hx
  have he : 2 * π * x ^ (3 / 5 : ℝ) / (θ * x) = d * x ^ (-(2 / 5 : ℝ)) := by
    rw [show (3 / 5 : ℝ) = -(2 / 5) + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
    unfold d
    field_simp
  rw [he]
  refine ⟨h1.le, ?_⟩
  have hc : x * (d * x ^ (-(2 / 5 : ℝ))) ^ 3 = d ^ 3 * x ^ (-(1 / 5 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, mul_left_comm,
      show -(1 / 5 : ℝ) = 1 + -(2 / 5) * (↑(3 : ℕ) : ℝ) by norm_num,
      Real.rpow_add hx 1, Real.rpow_one]
  rw [hc]
  exact h2.le

private lemma small_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - a) ≤ ε * x := by
  filter_upwards [(tendsto_order.mp (tendsto_rpow_neg_atTop ha)).2 ε hε,
    eventually_gt_atTop 0] with x h hx
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right h.le hx.le

private lemma fourier_controlled {c θ δ b : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hδ : 0 < δ)
    (hb : 0 < b) (hbd : 8 * b < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → (∀ n ∈ A, θ * N < n) →
      1 + c ≤ ∑ n ∈ A, (1 : ℝ) / n → (∑ n ∈ A, (1 : ℝ) / n) ≤ 7 / 4 →
      log (Q A) ≤ 7 * (N : ℝ) ^ (1 - δ) →
      Controlled ((N : ℝ) ^ (1 - b) / 4) ((N : ℝ) ^ (δ / 2)) A →
      ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually (minor_size hc hb hbd), hnat.eventually (tail_size hθ hc),
    hnat.eventually (center_size hθ),
    hnat.eventually (small_power hδ (show 0 < θ / 28 by positivity)),
    hnat.eventually (small_power hb hθ), hnat.eventually (eventually_ge_atTop (4 / θ)),
    eventually_ge_atTop 100] with N hmi hta hce hQθ hK hNθ hN
  intro A hA hlarge hmass hmass' hQ hctrl
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ0 := Real.rpow_le_rpow_of_exponent_le hn (show 1 - δ ≤ 1 by linarith)
  have hK0 := Real.rpow_le_rpow_of_exponent_le hn (show 1 - b ≤ 1 by linarith)
  rw [Real.rpow_one] at hQ0 hK0
  have hθN : 4 ≤ θ * N := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp hNθ
  exact spectral_contradiction hA hN hθ hlarge (by linarith) (by linarith) hθN hc hmass
    hmass' hctrl (by positivity) (by positivity) (by linarith) (by linarith)
    (T := (N : ℝ) ^ (3 / 5 : ℝ)) (by positivity) hmi hta hce.1 hce.2

private theorem circle_of_rich_blocks {c θ δ b a ρ : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hθ : 0 < θ) (hδ : 0 < δ) (hb : 0 < b) (hbd : 8 * b < δ) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ A D : Finset ℕ, A ⊆ Icc 1 N → (∀ n ∈ A, θ * N < n) →
      (∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ (N : ℝ) ^ (1 - δ)) →
      1 + c / 2 ≤ ∑ n ∈ A, (1 : ℝ) / n →
      (∀ d ∈ D, (N : ℝ) ^ (1 - b) < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d) →
      (∀ n ∈ A, ∃ d, d ∈ D ∧ d ∣ n) →
      (∑ d ∈ D, ρ * ((N : ℝ) / d)) ≤ c * θ * N / 8 →
      (∀ (u v : ℤ) (x y : ℝ), (N : ℝ) ^ a ≤ x → (N : ℝ) ^ a ≤ y →
        (u - v).natAbs ≤ N → ρ * x ≤ divCount u x → ρ * y ≤ divCount v y → u = v) →
      ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  have hlim := ((tendsto_rpow_neg_atTop (show 0 < δ / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 7
  have hlin := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4 / θ))
  filter_upwards [fourier_controlled (c := c / 4) (by positivity) hθ hδ hb hbd,
    (tendsto_order.mp hlim).2 (c * θ / 8) (by rw [mul_zero]; positivity), hlin,
    eventually_gt_atTop 1] with N hf hsmall hlin hN
  intro A D hA hlarge hsmooth hmass hD hcov hcost hrigid
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN4 : 4 ≤ θ * N := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp hlin
  obtain ⟨U, hU, hU1, hU2⟩ := trim_mass hc hc' hmass hlarge hN4
  let K := (N : ℝ) ^ (1 - b) / 4
  let L := (N : ℝ) ^ (δ / 2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hKN : 2 * K ≤ N := by
    have hk := Real.rpow_le_rpow_of_exponent_le hN'.le (show 1 - b ≤ 1 by linarith)
    rw [Real.rpow_one] at hk
    unfold K
    linarith
  have hD' : ∀ d ∈ D, 2 * K < d ∧ (N : ℝ) ^ a ≤ (N : ℝ) / d := by
    intro d hd
    exact ⟨by unfold K at *; linarith [(hD d hd).1], (hD d hd).2⟩
  have hL : 0 ≤ L := by unfold L; positivity
  have hQ := log_q_le (fun n hn => hsmooth n (hU hn)) (hU.trans hA)
  have hq : L * log (Q U) ≤ c * θ * N / 8 := by
    calc _ ≤ L * (7 * (N : ℝ) ^ (1 - δ)) := by gcongr
      _ = 7 * ((N : ℝ) ^ (-(δ / 2))) * N := by
            unfold L
            rw [mul_left_comm, ← Real.rpow_add hN0, mul_assoc 7,
              show δ / 2 + (1 - δ) = -(δ / 2) + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
      _ ≤ c * θ / 8 * N := mul_le_mul_of_nonneg_right hsmall.le hN0.le
      _ = _ := by ring
  obtain ⟨B, hB, hB1, hctrl⟩ := controlled_subset (by omega : 0 < N) hK hKN hρ hθ hL
    (hU.trans hA) (fun n hn => hlarge n (hU hn)) hD' (fun n hn => hcov n (hU hn))
    hU1 hq hcost hrigid
  have hBA := hB.trans hU
  obtain ⟨S, hS, hS1⟩ := hf B (hBA.trans hA) (fun n hn => hlarge n (hBA hn)) hB1
    ((sum_le_sum_of_subset_of_nonneg hB fun n _ _ => by positivity).trans hU2)
    (log_q_le (fun n hn => hsmooth n (hBA hn)) (hBA.trans hA)) hctrl
  exact ⟨S, hS.trans hBA, hS1⟩

end

/-- Sets of large integers without large prime-power divisors and with reciprocal sum above `1`
contain a subset with reciprocal sum `1`: for all `c, θ, δ > 0` and every large enough `N`, every
`A ⊆ (θ N, N]` whose elements have all their prime-power divisors at most `N ^ (1 - δ)` and with
`∑_{n ∈ A} 1/n ≥ 1 + c` has a subset `S` with `∑_{n ∈ S} 1/n = 1`. -/
private theorem eventually_exists_subset_sum_one_div_eq_one_of_smooth {c θ δ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (∀ n ∈ A, θ * N < n) →
      (∀ n ∈ A, ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ (N : ℝ) ^ (1 - δ)) →
      1 + c ≤ ∑ n ∈ A, (1 : ℝ) / n → ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  let b : ℝ := δ / 16
  have hb : 0 < b := by unfold b; positivity
  have hbd : 8 * b < δ := by unfold b; linarith
  let c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hc1 : c' ≤ 1 := min_le_right _ _
  have hcc : c' ≤ c := min_le_left _ _
  obtain ⟨a, ρ, ha, hρ, hblocks⟩ := rich_blocks hc' hθ hb
  filter_upwards [hblocks, close_rich_eq ha hρ,
    circle_of_rich_blocks (a := a) hc' hc1 hθ hδ hb hbd hρ] with N hbN hrN hfN
  intro A hA hlarge hsmooth hsum
  obtain ⟨B, hB, D, hmass, hD, hcover, hcost⟩ := hbN A hA hlarge (by linarith)
  obtain ⟨S, hS, hS1⟩ := hfN B D (hB.trans hA) (fun n hn => hlarge n (hB hn))
    (fun n hn => hsmooth n (hB hn)) hmass hD hcover hcost hrN
  exact ⟨S, hS.trans hB, hS1⟩

/-- Dense subsets of `{1, …, N}` contain a subset with reciprocal sum `1`: for every `ε > 0` and
every large enough `N`, every `A ⊆ {1, …, N}` with `|A| ≥ (1 - 1/e + ε) N` has a subset `S` with
`∑_{n ∈ S} 1/n = 1`. -/
private theorem eventually_exists_subset_sum_one_div_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (1 - 1 / Real.exp 1 + ε) * N ≤ A.card → ∃ S ⊆ A, ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  set e := Real.exp 1 with he
  have he2 : 2 ≤ e := by have := Real.add_one_le_exp 1; norm_num at this ⊢; linarith
  set ε' := min ε (1 / e) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'e : ε' ≤ 1 / e := min_le_right _ _
  obtain ⟨δ, hδ, hbad⟩ := exists_eventually_card_large_primePow_dvd_le (η := ε' / 4)
    (by positivity)
  filter_upwards [hbad, eventually_exists_subset_sum_one_div_eq_one_of_smooth (c := ε' / 2)
    (θ := ε' / 4) (by positivity) (by positivity) hδ, eventually_ge_atTop ⌈4 / ε'⌉₊]
    with N hbadN hcore hN
  intro A hA hcard
  have hN4 : 4 / ε' ≤ (N : ℝ) := (Nat.ceil_le.1 hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN4
  set P : ℕ → Prop := fun n => ε' / 4 * N < n ∧
    ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ (N : ℝ) ^ (1 - δ) with hP
  classical
  set A' := A.filter P with hA'
  have hA'sub : A' ⊆ Finset.Icc 1 N := (Finset.filter_subset _ _).trans hA
  -- The discarded elements are small or have a large prime-power divisor.
  have hsmall : (((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N).card : ℝ) ≤
      ε' / 4 * N := by
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N) ⊆
        Finset.Icc 1 ⌊ε' / 4 * (N : ℝ)⌋₊ := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn1).1, Nat.le_floor hn2⟩
    calc (((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊ε' / 4 * (N : ℝ)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ε' / 4 * N := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
  have hdisc : A.filter (fun n => ¬ P n) ⊆
      (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N) ∪
        (Finset.Icc 1 N).filter (fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
          (N : ℝ) ^ (1 - δ) < q) := by
    intro n hn
    obtain ⟨hnA, hnP⟩ := Finset.mem_filter.1 hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : ε' / 4 * N < n
    · right
      refine ⟨hA hnA, ?_⟩
      by_contra hq
      push Not at hq
      exact hnP ⟨h, fun q hq1 hq2 => hq q hq1 hq2⟩
    · left
      exact ⟨hA hnA, not_lt.1 h⟩
  have hcardA' : (1 - 1 / e + ε' / 2) * N ≤ (A'.card : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) P
    have hdisc' : ((A.filter fun n => ¬ P n).card : ℝ) ≤ ε' / 4 * N + ε' / 4 * N := by
      calc ((A.filter fun n => ¬ P n).card : ℝ)
          ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N) ∪
              (Finset.Icc 1 N).filter (fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
                (N : ℝ) ^ (1 - δ) < q)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hdisc
        _ ≤ (((Finset.Icc 1 N).filter fun n : ℕ => (n : ℝ) ≤ ε' / 4 * N).card : ℝ) +
              (((Finset.Icc 1 N).filter fun n => ∃ q : ℕ, IsPrimePow q ∧ q ∣ n ∧
                (N : ℝ) ^ (1 - δ) < q).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ ε' / 4 * N + ε' / 4 * N := add_le_add hsmall hbadN
    have hsplit' : (A'.card : ℝ) + ((A.filter fun n => ¬ P n).card : ℝ) = A.card := by
      exact_mod_cast hsplit
    nlinarith
  -- The kept elements have reciprocal sum at least `1 + ε' / 2`.
  have hmN : A'.card ≤ N := (Finset.card_le_card hA'sub).trans (by simp)
  have hsum : 1 + ε' / 2 ≤ ∑ n ∈ A', (1 : ℝ) / n := by
    have hlow := log_sub_log_le_sum_one_div hA'sub
    rw [Nat.cast_sub hmN] at hlow
    have hgap : (N : ℝ) - A'.card + 1 ≤ (1 / e - ε' / 4) * N := by
      have : (1 : ℝ) ≤ ε' / 4 * N := by
        rw [div_le_iff₀ hε'pos] at hN4
        linarith
      nlinarith
    have hx : 0 < 1 - e * ε' / 4 := by
      have : e * ε' ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hε'e
        linarith
      linarith
    have hfac : (1 / e - ε' / 4) * N = (1 - e * ε' / 4) * N / e := by
      field_simp
    have hpos1 : (0 : ℝ) < (N : ℝ) - A'.card + 1 := by
      have : (A'.card : ℝ) ≤ N := by exact_mod_cast hmN
      linarith
    have hlog1 : Real.log ((N : ℝ) - A'.card + 1) ≤
        Real.log (1 - e * ε' / 4) + Real.log N - 1 := by
      calc Real.log ((N : ℝ) - A'.card + 1) ≤ Real.log ((1 - e * ε' / 4) * N / e) :=
            Real.log_le_log hpos1 (hfac ▸ hgap)
        _ = Real.log (1 - e * ε' / 4) + Real.log N - 1 := by
            rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx.ne' hNpos.ne', he,
              Real.log_exp]
    have hlog2 : Real.log (1 - e * ε' / 4) ≤ -(e * ε' / 4) := by
      have := Real.log_le_sub_one_of_pos hx
      linarith
    have hlog3 : Real.log N ≤ Real.log (N + 1) := Real.log_le_log hNpos (by linarith)
    have hee : ε' / 2 ≤ e * ε' / 4 := by nlinarith
    linarith
  obtain ⟨S, hS, hS1⟩ := hcore A' hA'sub (fun n hn => (Finset.mem_filter.1 hn).2.1)
    (fun n hn => (Finset.mem_filter.1 hn).2.2) hsum
  exact ⟨S, hS.trans (Finset.filter_subset _ _), hS1⟩

/-- Upper bound: `A(N) < (1 - 1/e + ε) N` for every large enough `N`. -/
private theorem eventually_maxUnitSumFreeSize_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (maxUnitSumFreeSize N : ℝ) < (1 - 1 / Real.exp 1 + ε) * N := by
  filter_upwards [eventually_exists_subset_sum_one_div_eq_one hε] with N hN
  obtain ⟨A, hA, hcard, hfree⟩ := exists_unitSumFree_card_eq N
  by_contra hlt
  obtain ⟨S, hS, hsum⟩ := hN A hA (by rw [hcard]; exact not_lt.1 hlt)
  exact hfree S hS hsum

/--
Resolved true: Liu and Sawhney proved `A(N) = (1 - 1/e + o(1)) N`, disproving the Erdős-Graham guess
`A(N) = (1 + o(1)) N` (already refuted by Croot). erdosproblems.com/300 lists the problem as solved.
Source: T. F. Bloom, Erdős Problems, Problem #300, https://www.erdosproblems.com/300 (status SOLVED
(LEAN)); resolution: Y. P. Liu and M. Sawhney, On further questions regarding unit fractions,
arXiv:2404.07113 (2024), Theorem 1.3 (for N large, every A ⊆ [1, N] with |A| ≥ (1 - 1/e + ε)N has a
subset with reciprocal sum 1) and the sharpness remark after it; erdosproblems.com/300: Liu and
Sawhney proved A(N) = (1 - 1/e + o(1)) N (the lower bound is trivial; Croot, Ann. of Math. (2003),
545-556, had shown A(N) < cN for some c < 1), https://arxiv.org/abs/2404.07113.
-/
public theorem maxUnitSumFreeSizeAsymptotic_holds : maxUnitSumFreeSizeAsymptotic := by
  rw [maxUnitSumFreeSizeAsymptotic, tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hlim : Tendsto (fun N : ℕ => (1 - 1 / Real.exp 1) - 1 / (N : ℝ)) atTop
        (𝓝 (1 - 1 / Real.exp 1)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    filter_upwards [(tendsto_order.1 hlim).1 a ha, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [lt_div_iff₀ hN']
    have hmul := mul_lt_mul_of_pos_right hN hN'
    have heq : ((1 - 1 / Real.exp 1) - 1 / (N : ℝ)) * N = N - N / Real.exp 1 - 1 := by
      field_simp
    linarith [sub_div_exp_sub_one_le_maxUnitSumFreeSize N]
  · have hε : 0 < (b - (1 - 1 / Real.exp 1)) / 2 := by linarith
    filter_upwards [eventually_maxUnitSumFreeSize_lt hε, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_lt_iff₀ hN']
    calc (maxUnitSumFreeSize N : ℝ) < (1 - 1 / Real.exp 1 + (b - (1 - 1 / Real.exp 1)) / 2) * N :=
          hN
      _ ≤ b * N := by gcongr; linarith

end MathlibExt.NumberTheory.UnitSumFreeMaxSizeErdosProblem300Wanted
