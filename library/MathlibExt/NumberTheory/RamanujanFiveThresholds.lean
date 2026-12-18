/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Order.Floor.Semifield
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import Mathlib.Tactic.NormNum.Prime

/-!
# Ramanujan's first five dyadic prime-count thresholds

## References

* Jonathan Sondow, [*Ramanujan Primes and Bertrand's Postulate*](https://arxiv.org/pdf/0907.5232v2),
  Theorem 1, p. 1, and Example 1, p. 2.
-/

namespace MetaMathlibExt.RamanujanThresholds

open Nat (primeCounting primesLE_mono mem_primesLE le_floor floor_div_ofNat)

open Finset Real Chebyshev MetaMathlibExt.ExplicitPrimeEstimates

private abbrev delta (n : ℕ) := n.primeCounting - (n / 2).primeCounting

private theorem card_interval_primes (n : ℕ) : (n.primesLE \ (n / 2).primesLE).card = delta n := by
  simp [card_sdiff_of_subset (primesLE_mono (Nat.div_le_self n 2)), delta]

-- Each row gives five primes in the common intersection of the dyadic intervals
-- for all integer arguments in the indicated closed block.
private def blocks : List (ℕ × ℕ × Finset ℕ) := [
  (41, 45, {41, 37, 31, 29, 23}), (46, 57, {43, 41, 37, 31, 29}),
  (58, 73, {53, 47, 43, 41, 37}), (74, 117, {73, 71, 67, 61, 59}),
  (118, 201, {113, 109, 107, 103, 101}), (202, 361, {199, 197, 193, 191, 181}),
  (362, 673, {359, 353, 349, 347, 337}), (674, 1293, {673, 661, 659, 653, 647}),
  (1294, 2553, {1291, 1289, 1283, 1279, 1277}), (2554, 5061, {2551, 2549, 2543, 2539, 2531}),
  (5062, 10041, {5059, 5051, 5039, 5023, 5021}),
  (10042, 19945, {10039, 10037, 10009, 10007, 9973}),
  (19946, 39781, {19937, 19927, 19919, 19913, 19891}),
  (39782, 79465, {39779, 39769, 39761, 39749, 39733}),
  (79466, 158821, {79451, 79433, 79427, 79423, 79411})]

private theorem five_small {n : ℕ} (hn : 41 ≤ n) (hmax : n < 131072) : 5 ≤ delta n := by
  have hc : ∀ b ∈ blocks, 5 ≤ b.2.2.card ∧ ∀ p ∈ b.2.2, p.Prime ∧ b.2.1 / 2 < p ∧ p ≤ b.1 := by
    norm_num [blocks, Finset.card_insert_of_notMem]
  obtain ⟨b, hb, hlo, hhi⟩ : ∃ b ∈ blocks, b.1 ≤ n ∧ n ≤ b.2.1 := by simp [blocks]; omega
  obtain ⟨hc₅, hpr⟩ := hc _ hb
  rw [← card_interval_primes]; apply hc₅.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hP, h₁, h₂⟩ := hpr p hp
  exact mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨h₂.trans hlo, hP⟩, fun h ↦ by
    have := (mem_primesLE.mp h).1; omega⟩

private theorem five_large {n : ℕ} (hn : 131072 ≤ n) : 5 ≤ delta n := by
  have hhalf : (65536 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (by omega : 65536 ≤ n / 2)
  have hhalf' : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have h₁ := (theta_bounds_of_65536_le _ hhalf).1
  have h₂ := (theta_bounds_of_65536_le (n : ℝ) (by linarith)).2
  have hsum : theta n - theta (n / 2 : ℕ) ≤ (delta n : ℝ) * log n := by
    rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
      ← sum_sdiff_eq_sub (primesLE_mono (Nat.div_le_self n 2))]
    calc
      _ ≤ ∑ _p ∈ n.primesLE \ (n / 2).primesLE, log n := by
        apply sum_le_sum; intro p hp
        obtain ⟨hle, hP⟩ := mem_primesLE.mp (mem_sdiff.mp hp).1
        exact log_le_log (by exact_mod_cast hP.pos) (by exact_mod_cast hle)
      _ = _ := by simp [card_interval_primes]
  have hs : 256 ≤ sqrt n := (le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (by omega : 65536 ≤ n))
  have hlog : log n ≤ 2 * sqrt n := by
    have h := log_le_self (sqrt_nonneg (n : ℝ))
    rw [log_sqrt (by positivity)] at h; linarith
  by_contra! h
  have h' : (delta n : ℝ) ≤ 4 := by exact_mod_cast (by omega : delta n ≤ 4)
  nlinarith [mul_le_mul_of_nonneg_right h' (log_nonneg (by linarith)),
    sq_sqrt (show (0 : ℝ) ≤ n by positivity), mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg (n : ℝ))]

/-- **Ramanujan's first five dyadic prime thresholds.** For real $x$, the number of primes in
$(x/2,x]$ is at least $1,2,3,4,5$ when $x$ is at least $2,11,17,29,41$, respectively.

Source: J. Sondow, [*Ramanujan Primes and Bertrand's Postulate*](https://arxiv.org/pdf/0907.5232v2#page=1),
Theorem 1, p. 1 (Ramanujan). -/
public theorem _root_.Nat.primeCounting_dyadic_first_five (x : ℝ) :
    let D := primeCounting ⌊x⌋₊ - primeCounting ⌊x / 2⌋₊
    (2 ≤ x → 1 ≤ D) ∧ (11 ≤ x → 2 ≤ D) ∧ (17 ≤ x → 3 ≤ D) ∧
      (29 ≤ x → 4 ≤ D) ∧ (41 ≤ x → 5 ≤ D) := by
  rw [floor_div_ofNat]
  let n := ⌊x⌋₊
  have hsmall : ∀ n : Fin 41, (2 ≤ n.val → 1 ≤ delta n.val) ∧
      (11 ≤ n.val → 2 ≤ delta n.val) ∧ (17 ≤ n.val → 3 ≤ delta n.val) ∧
      (29 ≤ n.val → 4 ≤ delta n.val) ∧ (41 ≤ n.val → 5 ≤ delta n.val) := by decide +kernel
  by_cases h : n < 41
  · have hh := hsmall ⟨n, h⟩
    exact ⟨fun h ↦ hh.1 (le_floor h), fun h ↦ hh.2.1 (le_floor h),
      fun h ↦ hh.2.2.1 (le_floor h), fun h ↦ hh.2.2.2.1 (le_floor h),
      fun h ↦ hh.2.2.2.2 (le_floor h)⟩
  · have h5 : 5 ≤ delta n :=
      if h' : n < 131072 then five_small (by omega) h' else five_large (by omega)
    exact ⟨fun _ ↦ le_trans (by decide) h5, fun _ ↦ le_trans (by decide) h5,
      fun _ ↦ le_trans (by decide) h5, fun _ ↦ le_trans (by decide) h5, fun _ ↦ h5⟩

end MetaMathlibExt.RamanujanThresholds
