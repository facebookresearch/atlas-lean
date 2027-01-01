/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.BhMaxCard
import Mathlib.Analysis.Convex.Mul
import MathlibExt.Combinatorics.Additive.ThickBhSetsBounds
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers

/-!
# A strict unconditional bound for the shortest interval containing a `B_h`-set

Let `R_h(n)` be the largest size of a `B_h`-set contained in `{1, …, n}` (`bhMaxCard h n`) and
`R_h⁻¹(k)` the least `n` such that `{1, …, n}` contains a `B_h`-set with `k` elements
(`bhMinLength h k`). For `h ≥ 2`, `bhMinLength_lt_and_bhMaxCard_ge_explicit` gives
`R_h⁻¹(k) < k ^ h + 3 ^ (155 * h) * k ^ (h - 1 / 155)` for `k ≥ 4` and
`R_h(n) ≥ n ^ (1 / h) - 2 ^ 44 * n ^ (154 / (155 * h))` for `n ≥ h + 3`.

The bound for `R_h(n)` is `bhMaxCard_bhMinLength_bounds_unconditional`. The strict bound for
`R_h⁻¹(k)` uses a prime `q ≥ k` between consecutive 155th powers, for which
`R_h⁻¹(k) ≤ q ^ h - 1 < q ^ h`.
-/

namespace MetaMathlibExt

/-- For `h ≥ 2` and real `y > 0` with `k ≤ y ^ 155`, `R_h⁻¹(k) < (y + 2) ^ (155 * h)`. -/
private theorem bhMinLength_lt_pow {h k : ℕ} (hh : 2 ≤ h) {y : ℝ} (hy : 0 < y)
    (hk : k ≤ y ^ 155) : (bhMinLength h k : ℝ) < (y + 2) ^ (155 * h) := by
  obtain ⟨q, hq, hyq, hqy⟩ := exists_prime_between_pow_155 ⌈y⌉₊ (Nat.ceil_pos.mpr hy)
  have hkq : k ≤ q := by
    have : (k : ℝ) ≤ (⌈y⌉₊ : ℝ) ^ 155 := hk.trans (by gcongr; exact Nat.le_ceil y)
    exact le_trans (by exact_mod_cast this) hyq.le
  have hlt : bhMinLength h k < q ^ h :=
    (bhMinLength_le_of_isPrimePow hh hq.isPrimePow hkq).trans_lt
      (Nat.sub_lt (pow_pos hq.pos h) one_pos)
  calc (bhMinLength h k : ℝ) < (q : ℝ) ^ h := by exact_mod_cast hlt
    _ ≤ ((⌈y⌉₊ + 1 : ℝ) ^ 155) ^ h := by gcongr; exact_mod_cast hqy.le
    _ ≤ (y + 2) ^ (155 * h) := by
      rw [← pow_mul]
      gcongr ?_ ^ _
      linarith [Nat.ceil_lt_add_one hy.le]

/-- For real `y ≥ 1`, `(y + 2) ^ (n + 1) ≤ y ^ (n + 1) + 3 ^ (n + 1) * y ^ n`, by convexity of
`x ↦ x ^ (n + 1)` on the segment from `y` to `3 * y`. -/
private theorem add_two_pow_succ_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    (y + 2) ^ (n + 1) ≤ y ^ (n + 1) + 3 ^ (n + 1) * y ^ n := by
  have hy₀ : 0 < y := by linarith
  have hconv := (convexOn_pow (n + 1)).2 (Set.mem_Ici.mpr hy₀.le)
    (Set.mem_Ici.mpr (by positivity : 0 ≤ 3 * y)) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy))
    (inv_nonneg.mpr hy₀.le) (sub_add_cancel 1 y⁻¹)
  simp only [smul_eq_mul] at hconv
  calc (y + 2) ^ (n + 1) = ((1 - y⁻¹) * y + y⁻¹ * (3 * y)) ^ (n + 1) := by
        congr 1
        field_simp
        ring
    _ ≤ (1 - y⁻¹) * y ^ (n + 1) + y⁻¹ * (3 * y) ^ (n + 1) := hconv
    _ = y ^ (n + 1) + 3 ^ (n + 1) * y ^ n - y ^ n := by
        field_simp
        ring
    _ ≤ y ^ (n + 1) + 3 ^ (n + 1) * y ^ n := sub_le_self _ (by positivity)

@[expose] public section

/-- **Unconditional bounds for $R_h^{-1}(k)$, $k \ge 4$, and $R_h(n)$, $n \ge h + 3$.** Let
$h \ge 2$. Write $R_h(n)$ for the largest size of a $B_h$-set contained in $\{1, \dots, n\}$ and
$R_h^{-1}(k)$ for the least $n$ such that $\{1, \dots, n\}$ contains a $B_h$-set with $k$
elements. Then every natural number $k \ge 4$ satisfies
$R_h^{-1}(k) < k^h + 3^{155h} k^{h - 1/155}$, and every natural number $n \ge h + 3$ satisfies
$R_h(n) \ge n^{1/h} - 2^{44} n^{154/(155h)}$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 7 (`jis-2024-24.1.2-thm-7`). -/
public theorem bhMinLength_lt_and_bhMaxCard_ge_explicit {h : ℕ} (hh : 2 ≤ h) :
    (∀ k : ℕ, 4 ≤ k → (bhMinLength h k : ℝ) <
      (k : ℝ) ^ h + 3 ^ (155 * h) * (k : ℝ) ^ ((h : ℝ) - 1 / 155)) ∧
    ∀ n : ℕ, h + 3 ≤ n →
      (n : ℝ) ^ (1 / (h : ℝ)) - 2 ^ 44 * (n : ℝ) ^ ((154 : ℝ) / (155 * h)) ≤ bhMaxCard h n := by
  refine ⟨fun k hk ↦ ?_, fun n _ ↦ (bhMaxCard_bhMinLength_bounds_unconditional hh).1 n⟩
  set y : ℝ := (k : ℝ) ^ (1 / 155 : ℝ) with hy
  have hpow (j : ℕ) : y ^ j = (k : ℝ) ^ ((j : ℝ) / 155) := by
    rw [hy, ← Real.rpow_mul_natCast k.cast_nonneg, one_div_mul_eq_div]
  have hy₁ : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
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
  exact (hN ▸ bhMinLength_lt_pow hh (by linarith) hyk.ge).trans_le (add_two_pow_succ_le hy₁ N)

end

end MetaMathlibExt
