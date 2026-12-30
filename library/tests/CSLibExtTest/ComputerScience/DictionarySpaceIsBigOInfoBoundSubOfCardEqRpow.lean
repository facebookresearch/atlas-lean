/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.DictionarySpaceIsBigOInfoBoundSubOfCardEqRpow
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Tests for the information-theoretic space bound of a polynomial universe

* **Existential form of the big-O bound.** The big-O statement gives `K` and `n₀` with
  `|B(U n, n) - (c - 1) n log₂ n| ≤ K n` for every `n ≥ n₀` with `|U n| = n ^ c`.
* **Quadratic universe.** For `U n = Fin (n ^ 2)` every `n` satisfies `|U n| = n ^ 2`, so
  `B(U n, n) = n log₂ n + O(n)` along all `n`, and `B(U n, n) ∼ n log₂ n`.
* **Exponent `3 / 2`.** For `U n = Fin (√n ^ 3)`, with `√n` rounded down, `|U n| = n ^ (3 / 2)`
  holds for `n = m ^ 2` and fails for `n = 2`. Along `n = m ^ 2` the bound is
  `B(Fin (m ^ 3), m ^ 2) = m ^ 2 log₂ m + O(m ^ 2)`.
* **The bound can fail at `c = 1/2`.** For `U n = Fin √n` and `c = 1 / 2` the conclusion fails.
-/

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.DictionarySpaceIsBigOInfoBoundSubOfCardEqRpow

open Cslib.Algorithms.Lean.DictionarySpace
open Asymptotics Filter

/-! ### Existential form of the big-O bound -/

example {c : ℝ} (hc : 1 < c) (U : ℕ → Type*) [∀ n, Fintype (U n)] :
    ∃ (K : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c →
      |(infoBound (U n) n : ℝ) - (c - 1) * n * Real.logb 2 n| ≤ K * n := by
  obtain ⟨K, hK⟩ := (isBigO_infoBound_sub_of_card_eq_rpow hc U).bound
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_inf_principal.1 hK)
  exact ⟨K, n₀, fun n hn hcard ↦ by simpa using hn₀ n hn hcard⟩

/-! ### The quadratic universe `Fin (n ^ 2)` -/

/-- For `U n = Fin (n ^ 2)`, `B(U n, n) = n log₂ n + O(n)` along all `n`. -/
private theorem isBigO_infoBound_sq :
    (fun n : ℕ ↦ (infoBound (Fin (n ^ 2)) n : ℝ) - n * Real.logb 2 n) =O[atTop]
      fun n ↦ (n : ℝ) := by
  have h := isBigO_infoBound_sub_of_card_eq_rpow one_lt_two fun n ↦ Fin (n ^ 2)
  have hall : {n : ℕ | (Fintype.card (Fin (n ^ 2)) : ℝ) = (n : ℝ) ^ (2 : ℝ)} = Set.univ := by
    ext n
    simp
  rw [hall, principal_univ, inf_top_eq] at h
  refine h.congr_left fun n ↦ ?_
  ring

example : (fun n : ℕ ↦ (infoBound (Fin (n ^ 2)) n : ℝ)) ~[atTop]
    fun n ↦ (n : ℝ) * Real.logb 2 n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun n : ℕ ↦ Real.logb 2 n :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hlog))
  have hlittle : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n := by
    simpa using (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hone
  exact isBigO_infoBound_sq.trans_isLittleO hlittle

/-! ### Exponent `3 / 2`: only some `n` have a universe of size `n ^ c` -/

/-- At a perfect square `n = m ^ 2`, the universe `Fin (√n ^ 3)` has `n ^ (3 / 2)` elements. -/
private theorem card_sqrt_cube (m : ℕ) :
    (Fintype.card (Fin (Nat.sqrt (m ^ 2) ^ 3)) : ℝ) = ((m ^ 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Fintype.card_fin, Nat.sqrt_eq', Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2,
    ← Real.rpow_mul m.cast_nonneg, ← Real.rpow_natCast]
  norm_num

-- At `n = 2` the universe `Fin (√n ^ 3) = Fin 1` does not have `2 ^ (3 / 2)` elements.
example : (Fintype.card (Fin (Nat.sqrt 2 ^ 3)) : ℝ) ≠ ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 : Nat.sqrt 2 = 1 := by norm_num
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  simpa [h1] using h2.ne

example : (fun m : ℕ ↦ (infoBound (Fin (m ^ 3)) (m ^ 2) : ℝ) - (m : ℝ) ^ 2 * Real.logb 2 m)
    =O[atTop] fun m ↦ (m : ℝ) ^ 2 := by
  have h := isBigO_infoBound_sub_of_card_eq_rpow (c := 3 / 2) (by norm_num)
    fun n ↦ Fin (Nat.sqrt n ^ 3)
  have ht : Tendsto (fun m : ℕ ↦ m ^ 2) atTop (atTop ⊓ 𝓟 {n : ℕ |
      (Fintype.card (Fin (Nat.sqrt n ^ 3)) : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ)}) :=
    tendsto_inf.2 ⟨tendsto_pow_atTop two_ne_zero,
      tendsto_principal.2 (Eventually.of_forall card_sqrt_cube)⟩
  refine (h.comp_tendsto ht).congr (fun m ↦ ?_) fun m ↦ ?_
  · have hB : infoBound (Fin (Nat.sqrt (m ^ 2) ^ 3)) (m ^ 2) = infoBound (Fin (m ^ 3)) (m ^ 2) := by
      rw [infoBound, infoBound, Fintype.card_fin, Fintype.card_fin, Nat.sqrt_eq']
    simp only [Function.comp_apply, hB, Nat.cast_pow, Real.logb_pow]
    push_cast
    ring
  · simp

/-! ### The hypothesis `1 < c` -/

-- For `U n = Fin √n` and `n = 4 ^ k` with `k ≥ 1`, `|U n| = 2 ^ k = n ^ (1 / 2) < n`, so
-- `B(U n, n) = 0`, while `(c - 1) n log₂ n = -k 4 ^ k` is not `O(4 ^ k)`.
example : ¬(fun n : ℕ ↦ (infoBound (Fin (Nat.sqrt n)) n : ℝ) - (1 / 2 - 1) * n * Real.logb 2 n)
    =O[atTop ⊓ 𝓟 {n : ℕ | (Fintype.card (Fin (Nat.sqrt n)) : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ)}]
      fun n ↦ (n : ℝ) := by
  intro h
  have hsqrt (k : ℕ) : Nat.sqrt (4 ^ k) = 2 ^ k := by
    rw [show 4 ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, Nat.sqrt_eq']
  have ht : Tendsto (fun k : ℕ ↦ 4 ^ k) atTop (atTop ⊓ 𝓟 {n : ℕ |
      (Fintype.card (Fin (Nat.sqrt n)) : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ)}) := by
    refine tendsto_inf.2 ⟨tendsto_pow_atTop_atTop_of_one_lt (by norm_num),
      tendsto_principal.2 (Eventually.of_forall fun k ↦ ?_)⟩
    change (Fintype.card (Fin (Nat.sqrt (4 ^ k))) : ℝ) = ((4 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)
    rw [Fintype.card_fin, hsqrt, ← Real.sqrt_eq_rpow, eq_comm,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨K, hK⟩ := (h.comp_tendsto ht).bound
  obtain ⟨k, hk, hk1, hkK⟩ := (hK.and ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop K))).exists
  have hzero : infoBound (Fin (Nat.sqrt (4 ^ k))) (4 ^ k) = 0 := by
    rw [hsqrt, infoBound, Fintype.card_fin,
      Nat.choose_eq_zero_of_lt (Nat.pow_lt_pow_left (by norm_num) (by omega)), Nat.clog_zero_right]
  have hlog : Real.logb 2 ((4 ^ k : ℕ) : ℝ) = 2 * k := by
    rw [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, Nat.cast_pow, Real.logb_pow]
    simp
  have hpos : (0 : ℝ) < ((4 ^ k : ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply, hzero, hlog] at hk
  rw [Real.norm_of_nonneg hpos.le, show ((0 : ℕ) : ℝ) - (1 / 2 - 1) * ((4 ^ k : ℕ) : ℝ) * (2 * k) =
    k * ((4 ^ k : ℕ) : ℝ) by push_cast; ring, Real.norm_of_nonneg (by positivity)] at hk
  exact absurd (le_of_mul_le_mul_right hk hpos) hkK.not_ge

end CSLibExtTest.ComputerScience.DictionarySpaceIsBigOInfoBoundSubOfCardEqRpow
