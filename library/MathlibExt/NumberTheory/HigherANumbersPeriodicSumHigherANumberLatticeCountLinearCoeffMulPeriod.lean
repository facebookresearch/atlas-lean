/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The linear coefficient of higher `a`-numbers times a period

Let `A_r(n)` be the lattice-point count for the `r`-th higher `a`-number, `τ = (p + 1)/d` and
`γ = ((p - 1) r + (p + 1))/d`. If `A_r(n) = 1/2 (τ⁻¹ - γ⁻¹) p ^ (2 n) + λ n + ν(n)` for all large
`n`, where `ν` has the period `L`, and `L` is a multiple of the period of the base-`p` expansion
of `γ⁻¹`, then `λ L` is an integer.

## Proof

The difference of the expansion at `n + L` and at `n` is
`λ L = A_r(n + L) - A_r(n) - 1/2 (τ⁻¹ - γ⁻¹) p ^ (2 n) (p ^ (2 L) - 1)`. The counts are integers.
For large `n` so are `1/2 τ⁻¹ p ^ (2 n) (p ^ (2 L) - 1)`, since `p + 1` divides `p ^ (2 L) - 1`
with a quotient divisible by `p - 1`, and `1/2 γ⁻¹ p ^ (2 n) (p ^ (2 L) - 1)`, since the
prime-to-`p` part of the denominator of `γ⁻¹` divides `p ^ L - 1`. The factor `1/2` is absorbed by
`p ^ (2 n) (p - 1)` and by `p ^ n (p ^ L + 1)`, which are even for `n ≥ 1`.

## References

* [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*
  (Corollary 8)][booher2026higheranumbers]
-/

namespace MetaMathlibExt

/- The lattice-point count is an integer. -/
private lemma exists_int_latticeCount (p d r n : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ z : ℤ, higherANumberLatticeCount p d r n = z := by
  obtain ⟨k, hk⟩ := hd
  have hp := (Fact.out : p.Prime).one_lt
  have hd0 : (d : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    rintro rfl
    omega
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.le]
    exact_mod_cast hk
  unfold higherANumberLatticeCount
  generalize ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ = t
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self t
  have hmQ : (t : ℚ) * (t + 1) = 2 * m := by exact_mod_cast hm.trans (two_mul m).symm
  generalize Finset.card _ = c
  refine ⟨r * k * m + c, ?_⟩
  rw [hkQ]
  push_cast
  field_simp
  linear_combination (r : ℚ) * k * hmQ

/- `p ^ n (p ^ L + 1)` is even for `n ≥ 1`. -/
private lemma even_pow_mul_pow_add_one (p L : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Even (p ^ n * (p ^ L + 1)) := by
  rcases Nat.even_or_odd p with h | h
  · exact (h.pow_of_ne_zero (by omega)).mul_right _
  · exact (h.pow.add_one).mul_left _

/- The term of `y` in the leading coefficient changes by an integer over `L` steps. -/
private lemma exists_int_half_mul (p : ℕ) [Fact p.Prime] (y : ℚ) {L n : ℕ}
    (hL : basePPeriod p y ∣ L) (hn : 1 ≤ n) (hy : padicValNat p y.den ≤ n) :
    ∃ z : ℤ, 1 / 2 * y * (p : ℚ) ^ (2 * n) * ((p : ℚ) ^ (2 * L) - 1) = z := by
  have hdvd : (primeToPDen p y : ℤ) ∣ (p : ℤ) ^ L - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [basePPeriod, orderOf_dvd_iff_pow_eq_one] at hL
    push_cast
    rw [hL, sub_self]
  have hden : (y.den : ℤ) ∣ (p : ℤ) ^ n * ((p : ℤ) ^ L - 1) := by
    have h : primeToPDen p y * p ^ padicValNat p y.den = y.den := by
      rw [primeToPDen, Nat.padicValNat_def]
      exact Nat.div_mul_cancel (pow_multiplicity_dvd _ _)
    rw [← h, Nat.cast_mul, mul_comm]
    exact mul_dvd_mul (by exact_mod_cast pow_dvd_pow p hy) hdvd
  obtain ⟨a, ha⟩ := hden
  obtain ⟨m, hm⟩ := even_pow_mul_pow_add_one p L hn
  refine ⟨y.num * a * m, ?_⟩
  have haQ : (p : ℚ) ^ n * ((p : ℚ) ^ L - 1) = y.den * a := by exact_mod_cast ha
  have hmQ : (p : ℚ) ^ n * ((p : ℚ) ^ L + 1) = 2 * m := by exact_mod_cast hm.trans (two_mul m).symm
  have hyQ : y * y.den = y.num := Rat.mul_den_eq_num y
  calc 1 / 2 * y * (p : ℚ) ^ (2 * n) * ((p : ℚ) ^ (2 * L) - 1)
      = 1 / 2 * y * ((p : ℚ) ^ n * ((p : ℚ) ^ L - 1)) * ((p : ℚ) ^ n * ((p : ℚ) ^ L + 1)) := by ring
    _ = y * y.den * a * m := by rw [haQ, hmQ]; ring
    _ = _ := by rw [hyQ]; push_cast; ring

/- The term of `τ⁻¹` in the leading coefficient changes by an integer over any `L` steps. -/
private lemma exists_int_half_mul_inv_towerTau (p d L : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℤ, 1 / 2 * (towerTau p d)⁻¹ * (p : ℚ) ^ (2 * n) * ((p : ℚ) ^ (2 * L) - 1) = z := by
  obtain ⟨m, hm⟩ : Even ((p : ℤ) ^ (2 * n) * (p - 1)) := by
    rcases Nat.even_or_odd p with h | h
    · exact ((by exact_mod_cast h : Even (p : ℤ)).pow_of_ne_zero (by omega)).mul_right _
    · exact ((by exact_mod_cast h : Odd (p : ℤ)).sub_odd odd_one).mul_left _
  have hgeom := geom_sum_mul ((p : ℚ) ^ 2) L
  refine ⟨d * m * ∑ i ∈ Finset.range L, ((p : ℤ) ^ 2) ^ i, ?_⟩
  have hmQ : (p : ℚ) ^ (2 * n) * ((p : ℚ) - 1) = 2 * m := by
    exact_mod_cast hm.trans (two_mul m).symm
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [towerTau, inv_div, pow_mul (p : ℚ) 2 L, ← hgeom]
  push_cast
  calc 1 / 2 * ((d : ℚ) / (p + 1)) * (p : ℚ) ^ (2 * n) *
        ((∑ i ∈ Finset.range L, ((p : ℚ) ^ 2) ^ i) * ((p : ℚ) ^ 2 - 1))
      = 1 / 2 * d * ((p : ℚ) ^ (2 * n) * ((p : ℚ) - 1)) *
          ∑ i ∈ Finset.range L, ((p : ℚ) ^ 2) ^ i := by
        field_simp
        ring
    _ = _ := by rw [hmQ]; ring

public section

/-- **The linear coefficient times a period is an integer.** Let $p$ be a prime, let $d$ be a
natural number dividing $p - 1$, let $r$ be a natural number, let $\tau = (p + 1)/d$ and
$\gamma = ((p - 1) r + (p + 1))/d$, and for each natural number $n$ let $A_r(n)$ be the
lattice-point count for the $r$-th higher $a$-number at level $n$. Let $\lambda$ be a rational
number, $\nu$ a function from the natural numbers to the rationals, and $N$ and $L$ natural
numbers such that, for every $n \ge N$, $\nu(n + L) = \nu(n)$ and
$A_r(n) = \frac{1}{2} (\tau^{-1} - \gamma^{-1}) p^{2n} + \lambda n + \nu(n)$. If $L$ is a multiple
of the period of the base-$p$ expansion of $\gamma^{-1}$ (the order of $p$ modulo the prime-to-$p$
part of the denominator of $\gamma^{-1}$), then $\lambda L$ is an integer.

The source states this for $r \ge 1$ and the minimal period $L$ of $\nu$, without the condition on
the period of $\gamma^{-1}$. That condition cannot be dropped (derived here).

Source: [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*
(Corollary 8)][booher2026higheranumbers] (`integers-2026-A78-cor-8`), corrected as above. -/
theorem higherANumberLatticeCount_linear_coeff_mul_period (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (r : ℕ) (lam : ℚ) (ν : ℕ → ℚ) (N L : ℕ)
    (hLγ : basePPeriod p (towerGamma p d r)⁻¹ ∣ L)
    (hν : ∀ n ≥ N, ν (n + L) = ν n)
    (hexp : ∀ n ≥ N, higherANumberLatticeCount p d r n =
      1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) + lam * n + ν n) :
    ∃ z : ℤ, lam * L = z := by
  set n := N + 1 + padicValNat p ((towerGamma p d r)⁻¹).den with hn
  obtain ⟨a, ha⟩ := exists_int_latticeCount p d r n hd
  obtain ⟨b, hb⟩ := exists_int_latticeCount p d r (n + L) hd
  obtain ⟨s, hs⟩ := exists_int_half_mul_inv_towerTau p d L (n := n) (by omega)
  obtain ⟨t, ht⟩ := exists_int_half_mul p (towerGamma p d r)⁻¹ hLγ (n := n) (by omega) (by omega)
  refine ⟨b - a - s + t, ?_⟩
  have h1 := hexp n (by omega)
  have h2 := hexp (n + L) (by omega)
  rw [hν n (by omega), mul_add, pow_add, Nat.cast_add] at h2
  push_cast
  rw [← ha, ← hb, ← hs, ← ht, h1, h2]
  ring

end

end MetaMathlibExt
