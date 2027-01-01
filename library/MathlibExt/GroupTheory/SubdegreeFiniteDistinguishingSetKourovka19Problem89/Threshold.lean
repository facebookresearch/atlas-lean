/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Degree and base size estimates

A constraint for every prime up to `t` bounds their number in terms of the
kernel order. The least common multiple of the integers up to `t` then bounds
`t` itself. We also choose parameters for sampling and counting in large degrees.
-/

namespace DistinguishingSet

open Finset

private theorem prime_count {t m d : ℕ} (hm : 0 < m) (hmd : m ≤ 2 ^ d)
    (hpr : ∀ r : ℕ, r.Prime → r ≤ t → r ∣ m ∨ 2 ^ (r - 1) ≤ m) :
    #(Nat.primesLE t) ≤ 2 * d + 2 := by
  have hsub : Nat.primesLE t ⊆ m.primeFactors ∪ range (d + 2) := by
    intro r hr
    obtain ⟨hrt, hp⟩ := Nat.mem_primesLE.mp hr
    rcases hpr r hp hrt with hd | he
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans hmd)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have hprod : 2 ^ #m.primeFactors ≤ m := by
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors, p :=
        prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hprod.trans hmd)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hcard
  omega

private theorem prime_length {t m d l : ℕ} (ht : t < 2 ^ l) (hm : 0 < m) (hmd : m ≤ 2 ^ d)
    (hpr : ∀ r : ℕ, r.Prime → r ≤ t → r ∣ m ∨ 2 ^ (r - 1) ≤ m) :
    t ≤ l * (2 * d + 3) := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have hu : Nat.lcmUpto t ≤ (2 ^ l) ^ #(Nat.primesLE t) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← prod_const]
    exact prod_le_prod fun _ _ => (Nat.pow_log_le_self _ ht0).trans ht.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (t + 1) * Nat.lcmUpto t := Chebyshev.two_pow_le_mul_lcmUpto t
    _ ≤ 2 ^ l * (2 ^ l) ^ #(Nat.primesLE t) := Nat.mul_le_mul ht hu
    _ ≤ _ := by
      rw [← pow_succ', ← pow_mul]
      have := prime_count hm hmd hpr
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

/-- Let `l` be positive, `324 l² ≤ n < 2 ^ l`, `t ≤ n`, and `512 l³ b ≤ 2 n`.
Suppose `0 < m ≤ n ^ b` and every prime `r ≤ t` divides `m` or satisfies
`2 ^ (r - 1) ≤ m`. Then `36 l (t + b) ≤ n`. -/
public theorem combined_length {n l t b m : ℕ} (hl : 0 < l)
    (hn : 324 * l ^ 2 ≤ n) (hnl : n < 2 ^ l) (ht : t ≤ n)
    (hb : 512 * l ^ 3 * b ≤ 2 * n) (hm : 0 < m) (hmb : m ≤ n ^ b)
    (hpr : ∀ r : ℕ, r.Prime → r ≤ t → r ∣ m ∨ 2 ^ (r - 1) ≤ m) :
    36 * l * (t + b) ≤ n := by
  have hmd : m ≤ 2 ^ (l * b) := by
    rw [pow_mul]
    exact hmb.trans (Nat.pow_le_pow_left hnl.le _)
  have h := prime_length (ht.trans_lt hnl) hm hmd hpr
  calc
    _ ≤ 36 * l * (l * (2 * (l * b) + 3) + b) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ = 72 * (l ^ 3 * b) + 108 * l ^ 2 + 36 * (l * b) := by ring
    _ ≤ n := by
      have hle := Nat.mul_le_mul_right b (Nat.pow_le_pow_right hl (by decide : 1 ≤ 3))
      rw [pow_one] at hle
      rw [mul_assoc] at hb
      omega

private theorem eventual_size (c : ℕ) (hc : 0 < c) :
    ∃ K : ℕ, 6 ≤ K ∧ ∀ n : ℕ, K < n → c * (Nat.log 2 n + 1) ^ 28 < n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 28 (show (1 : ℝ) < 2 by norm_num)
  have he := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * c) by positivity))
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp he
  refine ⟨max 6 (2 ^ k), le_max_left _ _, fun n hn => ?_⟩
  let l := Nat.log 2 n + 1
  have hkn : 2 ^ k ≤ n := (le_max_right _ _).trans hn.le
  have hl : k ≤ l := (Nat.le_log_of_pow_le (by decide) hkn).trans (Nat.le_succ _)
  have hx : (l : ℝ) ^ 28 / 2 ^ l < 1 / (2 * c) := hk _ hl
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hx
  have ht : l ^ 28 * (2 * c) < 2 ^ l := by exact_mod_cast hx
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ^ l ≤ n * 2 := by
    unfold l
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hn0)
  change c * l ^ 28 < n
  rw [mul_comm 2 c, ← mul_assoc, mul_comm _ c] at ht
  exact Nat.lt_of_mul_lt_mul_right (ht.trans_le h2)

/-- There is a threshold `K ≥ 6` such that for each `n > K`, some positive `l`
satisfies `324 l² < n < 2 ^ l` and, for `s = 512 l³` and `k = 3 l`,
all three bounds `n² s < 2 ^ k`, `2 s³ k ≤ n`, and `3 (s² k) ^ 4 < n`. -/
public theorem degree_parameters :
    ∃ K : ℕ, 6 ≤ K ∧ ∀ n : ℕ, K < n → ∃ l : ℕ, 0 < l ∧
      324 * l ^ 2 < n ∧ n < 2 ^ l ∧
      n ^ 2 * (512 * l ^ 3) < 2 ^ (3 * l) ∧
      2 * (512 * l ^ 3) ^ 3 * (3 * l) ≤ n ∧
      3 * ((512 * l ^ 3) ^ 2 * (3 * l)) ^ 4 < n := by
  obtain ⟨K, hK, hk⟩ := eventual_size (3 * (512 ^ 2 * 3) ^ 4) (by decide)
  refine ⟨K, hK, fun n hn => ?_⟩
  let l := Nat.log 2 n + 1
  have hl : 0 < l := Nat.succ_pos _
  have hlo : 3 * (512 ^ 2 * 3) ^ 4 * l ^ 28 < n := hk n hn
  have hhi : n < 2 ^ l := Nat.lt_pow_succ_log_self (by decide) _
  have lower {a d : ℕ} (ha : a ≤ 3 * (512 ^ 2 * 3) ^ 4) (hd : d ≤ 28) : a * l ^ d < n :=
    lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_right hl hd)) hlo
  refine ⟨l, hl, lower (by decide) (by decide), hhi, ?_, ?_, ?_⟩
  · have hs : 512 * l ^ 3 < n := lower (by decide) (by decide)
    calc
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hs.le
      _ = n ^ 3 := (pow_succ _ _).symm
      _ < (2 ^ l) ^ 3 := Nat.pow_lt_pow_left hhi (by decide)
      _ = _ := by rw [← pow_mul, mul_comm]
  · rw [show 2 * (512 * l ^ 3) ^ 3 * (3 * l) = (2 * 512 ^ 3 * 3) * l ^ 10 by ring]
    exact (lower (by decide) (by decide)).le
  · convert hlo using 1
    ring

end DistinguishingSet
