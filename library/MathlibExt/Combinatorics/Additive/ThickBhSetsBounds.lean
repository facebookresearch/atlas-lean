/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.BhMaxCard
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers

/-!
# Unconditional bounds for the extremal sizes of `B_h`-sets

Let `R_h(n)` be the largest size of a `B_h`-set contained in `{1, …, n}` (`bhMaxCard h n`) and
`R_h⁻¹(k)` the least `n` such that `{1, …, n}` contains a `B_h`-set with `k` elements
(`bhMinLength h k`). For `h ≥ 2`, `bhMaxCard_bhMinLength_bounds_unconditional` gives
`R_h(n) ≥ n ^ (1 / h) - 2 ^ 44 * n ^ (154 / (155 * h))` for every natural number `n` and
`R_h⁻¹(k) ≤ k ^ h + 3 ^ (155 * h) * k ^ (h - 1 / 155)` for every natural number `k`.
-/

namespace MetaMathlibExt

/-- For `h ≥ 2` and real `y ≥ 0` with `y ^ (155 * h) ≤ n`, `R_h(n) ≥ y ^ 155 - 310 * y ^ 154`. -/
private theorem pow_sub_le_bhMaxCard {h n : ℕ} (hh : 2 ≤ h) {y : ℝ} (hy : 0 ≤ y)
    (hn : (y ^ 155) ^ h ≤ n) : y ^ 155 - 310 * y ^ 154 ≤ bhMaxCard h n := by
  rcases lt_or_ge y 2 with hy₂ | hy₂
  · calc y ^ 155 - 310 * y ^ 154 = y ^ 154 * (y - 310) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      _ ≤ bhMaxCard h n := Nat.cast_nonneg _
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (by exact_mod_cast hy₂))
  have hmy : (m + 2 : ℝ) ≤ y := by exact_mod_cast hm ▸ Nat.floor_le hy
  have hym : y < m + 3 := by
    have := hm ▸ Nat.lt_floor_add_one y
    push_cast at this
    linarith
  obtain ⟨q, hq, hmq, hqm⟩ := exists_prime_between_pow_155 (m + 1) (by omega)
  have hqy : (q : ℝ) ≤ y ^ 155 := by
    calc (q : ℝ) ≤ (m + 2) ^ 155 := by exact_mod_cast hqm.le
      _ ≤ y ^ 155 := by gcongr
  have hqn : q ^ h ≤ n := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg q) hqy h).trans hn
  have hqR : (q : ℝ) ≤ bhMaxCard h n := by
    exact_mod_cast le_bhMaxCard_of_isPrimePow hh hq.isPrimePow (by omega)
  have hmq' : (m + 1 : ℝ) ^ 155 ≤ q := by exact_mod_cast hmq.le
  have hsub : y ^ 155 - (m + 1 : ℝ) ^ 155 ≤ 310 * y ^ 154 := by
    calc y ^ 155 - (m + 1 : ℝ) ^ 155 ≤ |y ^ 155 - (m + 1 : ℝ) ^ 155| := le_abs_self _
      _ ≤ |y - (m + 1)| * (155 : ℕ) * max |y| |(m + 1 : ℝ)| ^ 154 := abs_pow_sub_pow_le _ _ 155
      _ = (y - (m + 1)) * 155 * y ^ 154 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ y - (m + 1)), abs_of_nonneg hy,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1), max_eq_left (by linarith),
          Nat.cast_ofNat]
      _ ≤ 310 * y ^ 154 := by
        gcongr
        linarith
  exact (sub_le_comm.mp hsub).trans (hmq'.trans hqR)

/-- For `h ≥ 2` and real `y ≥ 1` with `k ≤ y ^ 155`, `R_h⁻¹(k) ≤ (y + 2) ^ (155 * h)`. -/
private theorem bhMinLength_le_pow {h k : ℕ} (hh : 2 ≤ h) {y : ℝ} (hy : 1 ≤ y)
    (hk : k ≤ y ^ 155) : (bhMinLength h k : ℝ) ≤ (y + 2) ^ (155 * h) := by
  obtain ⟨q, hq, hyq, hqy⟩ :=
    exists_prime_between_pow_155 ⌈y⌉₊ (Nat.one_le_ceil_iff.mpr (by linarith))
  have hkq : k ≤ q := by
    have : (k : ℝ) ≤ q := by
      calc (k : ℝ) ≤ y ^ 155 := hk
        _ ≤ (⌈y⌉₊ : ℝ) ^ 155 := by gcongr; exact Nat.le_ceil y
        _ ≤ q := by exact_mod_cast hyq.le
    exact_mod_cast this
  calc (bhMinLength h k : ℝ) ≤ (q : ℝ) ^ h := by
        exact_mod_cast (bhMinLength_le_of_isPrimePow hh hq.isPrimePow hkq).trans (Nat.sub_le _ _)
    _ ≤ ((⌈y⌉₊ + 1 : ℝ) ^ 155) ^ h := by gcongr; exact_mod_cast hqy.le
    _ ≤ (y + 2) ^ (155 * h) := by
      rw [← pow_mul]
      gcongr ?_ ^ _
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]

/-- For real `y ≥ 1`, `(y + 2) ^ (n + 1) ≤ y ^ (n + 1) + (3 ^ (n + 1) - 1) * y ^ n`. -/
private theorem add_two_pow_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    (y + 2) ^ (n + 1) ≤ y ^ (n + 1) + (3 ^ (n + 1) - 1) * y ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h₃ : (0 : ℝ) ≤ 3 ^ (n + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc (y + 2) ^ (n + 2) = (y + 2) * (y + 2) ^ (n + 1) := pow_succ' _ _
      _ ≤ (y + 2) * (y ^ (n + 1) + (3 ^ (n + 1) - 1) * y ^ n) := by gcongr
      _ = y ^ (n + 2) + (3 ^ (n + 1) + 1) * y ^ (n + 1) + 2 * (3 ^ (n + 1) - 1) * y ^ n := by ring
      _ ≤ y ^ (n + 2) + (3 ^ (n + 1) + 1) * y ^ (n + 1) + 2 * (3 ^ (n + 1) - 1) * y ^ (n + 1) := by
        gcongr
        omega
      _ = y ^ (n + 2) + (3 ^ (n + 2) - 1) * y ^ (n + 1) := by ring

@[expose] public section

/-- **Unconditional bounds for $R_h(n)$ and $R_h^{-1}(k)$.** Let $h \ge 2$. Write $R_h(n)$ for the
largest size of a $B_h$-set contained in $\{1, \dots, n\}$, with $R_h(0) = 0$, and $R_h^{-1}(k)$
for the least $n$ such that $\{1, \dots, n\}$ contains a $B_h$-set with $k$ elements, with
$R_h^{-1}(0) = 0$ (a $B_h$-set is nonempty). Then every natural number $n$ satisfies
$R_h(n) \ge n^{1/h} - 2^{44} n^{154/(155h)}$, and every natural number $k$ satisfies
$R_h^{-1}(k) \le k^h + 3^{155h} k^{h - 1/155}$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 5(a) (`jis-2024-24.1.2-thm-5`). -/
public theorem bhMaxCard_bhMinLength_bounds_unconditional {h : ℕ} (hh : 2 ≤ h) :
    (∀ n : ℕ, (n : ℝ) ^ (1 / (h : ℝ)) - 2 ^ 44 * (n : ℝ) ^ ((154 : ℝ) / (155 * h)) ≤
      bhMaxCard h n) ∧
    ∀ k : ℕ, (bhMinLength h k : ℝ) ≤
      (k : ℝ) ^ h + 3 ^ (155 * h) * (k : ℝ) ^ ((h : ℝ) - 1 / 155) := by
  have hh₀ : (h : ℝ) ≠ 0 := by positivity
  constructor
  · intro n
    set y : ℝ := (n : ℝ) ^ (1 / (155 * h : ℝ)) with hy
    have hpow (j : ℕ) : y ^ j = (n : ℝ) ^ ((j : ℝ) / (155 * h)) := by
      rw [hy, ← Real.rpow_mul_natCast n.cast_nonneg, one_div_mul_eq_div]
    have hy₀ : 0 ≤ y := by positivity
    have hyn : (y ^ 155) ^ h = n := by
      rw [← pow_mul, hpow, Nat.cast_mul, Nat.cast_ofNat, div_self (by positivity), Real.rpow_one]
    have h₁ : (n : ℝ) ^ (1 / (h : ℝ)) = y ^ 155 := by
      rw [hpow, Nat.cast_ofNat]
      congr 1
      field_simp
    have h₂ : (n : ℝ) ^ ((154 : ℝ) / (155 * h)) = y ^ 154 := by
      rw [hpow, Nat.cast_ofNat]
    rw [h₁, h₂]
    refine le_trans ?_ (pow_sub_le_bhMaxCard hh hy₀ hyn.le)
    gcongr
    norm_num
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [bhMinLength_zero, Nat.cast_zero]
      positivity
    set y : ℝ := (k : ℝ) ^ (1 / 155 : ℝ) with hy
    have hpow (j : ℕ) : y ^ j = (k : ℝ) ^ ((j : ℝ) / 155) := by
      rw [hy, ← Real.rpow_mul_natCast k.cast_nonneg, one_div_mul_eq_div]
    have hy₁ : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
    have hyk : y ^ 155 = k := by
      rw [hpow, Nat.cast_ofNat, div_self (by norm_num), Real.rpow_one]
    obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 155 * h by omega)
    have h₁ : (k : ℝ) ^ h = y ^ (N + 1) := by rw [← hN, pow_mul, hyk]
    have h₂ : (k : ℝ) ^ ((h : ℝ) - 1 / 155) = y ^ N := by
      have : (155 * h : ℝ) = N + 1 := by exact_mod_cast hN
      rw [hpow]
      congr 1
      linarith
    rw [h₁, h₂, hN]
    calc (bhMinLength h k : ℝ) ≤ (y + 2) ^ (N + 1) := hN ▸ bhMinLength_le_pow hh hy₁ hyk.ge
      _ ≤ y ^ (N + 1) + (3 ^ (N + 1) - 1) * y ^ N := add_two_pow_le hy₁ N
      _ ≤ y ^ (N + 1) + 3 ^ (N + 1) * y ^ N := by
        gcongr
        linarith

end

end MetaMathlibExt
