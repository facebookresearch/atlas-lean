/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Congruences for repintegers

Write `B = b ^ (Nat.digits b k).length`. When `2 ≤ B`, repeating the digits of `k` in base `b`
with no intervening zeros gives `k` times a geometric sum with ratio `B`. For a prime `p`, this
repinteger is congruent to `k` modulo `p` when `t ≥ 1` and both `p` and `p - 1` divide `t - 1`.
The factor `p` accounts for the case `B ≡ 1 [MOD p]`, where the sum is congruent to `t`.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes,
  Leif Schaumann, and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*,
  INTEGERS 26 (2026), [Article A12](https://math.colgate.edu/~integers/aa12/aa12.pdf), pp. 1–13,
  Section 1 (p. 2) and Theorem 3.3 (p. 5).
* `repinteger_eq_sum` and `repinteger_modEq` are extracted from
  `MathlibExt.NumberTheory.InfiniteRieselRepintegers`, where they generalized the corresponding
  arguments in `MathlibExt.NumberTheory.InfiniteRieselRepdigits` for a single repeated digit.
-/

namespace MetaMathlibExt

/-- **Geometric sum for a repinteger.** When the block radix $B = b^\ell$ is at least $2$, where
$\ell$ is the number of base-$b$ digits of $k$, the repinteger with $t$ copies of $k$ is
$k\sum_{i=0}^{t-1} B^i$. -/
public theorem repinteger_eq_sum {b k t : ℕ} (hB : 2 ≤ b ^ (Nat.digits b k).length) :
    repstring b k 0 t = k * ∑ i ∈ Finset.range t, (b ^ (Nat.digits b k).length) ^ i := by
  let B := b ^ (Nat.digits b k).length
  have hB₂ : 2 ≤ B := hB
  have hgeom := geom_sum_mul_of_one_le (by omega : 1 ≤ B) t
  have hpos : 0 < B - 1 := by omega
  rw [repstring, zero_add, pow_mul]
  change k * (B ^ t - 1) / (B - 1) = k * ∑ i ∈ Finset.range t, B ^ i
  rw [← hgeom, ← mul_assoc, Nat.mul_div_cancel _ hpos]

/-- **Repintegers preserving a prime residue.** Let $p$ be prime and the block radix $b^\ell$ be at
least $2$, where $\ell$ is the number of base-$b$ digits of $k$. If $t \ge 1$ and both $p$ and
$p-1$ divide $t-1$, then the repinteger with $t$ copies of $k$ is congruent to $k$ modulo $p$. -/
public theorem repinteger_modEq {b k t p : ℕ} (hp : p.Prime)
    (hB : 2 ≤ b ^ (Nat.digits b k).length) (ht : 1 ≤ t)
    (hpt : p ∣ t - 1) (hperiod : p - 1 ∣ t - 1) : repstring b k 0 t ≡ k [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  let B := b ^ (Nat.digits b k).length
  have hsum : ∑ i ∈ Finset.range t, (B : ZMod p) ^ i = 1 := by
    by_cases hB₁ : (B : ZMod p) = 1
    · have ht₁ : (t : ZMod p) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff t 1 p).2
        (((Nat.modEq_iff_dvd' ht).2 hpt).symm)
      simpa only [hB₁, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_one] using ht₁
    · have hpow : (B : ZMod p) ^ t = (B : ZMod p) := by
        by_cases hB₀ : (B : ZMod p) = 0
        · rw [hB₀, zero_pow (by omega : t ≠ 0)]
        · obtain ⟨q, hq⟩ := hperiod
          have ht_eq : t = (p - 1) * q + 1 := by omega
          rw [ht_eq, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hB₀, one_pow, one_mul,
            pow_one]
      apply mul_right_cancel₀ (sub_ne_zero.mpr hB₁)
      rw [geom_sum_mul, hpow, one_mul]
  rw [← ZMod.natCast_eq_natCast_iff, repinteger_eq_sum hB]
  change ((k * ∑ i ∈ Finset.range t, B ^ i : ℕ) : ZMod p) = k
  push_cast
  rw [hsum, mul_one]

end MetaMathlibExt
