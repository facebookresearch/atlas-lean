/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-!
# A congruence modulo four for odd designated-summand partitions

The counts at `2 ^ α * (4 * n + 3)` are divisible by four. The reduced generating
function and the integral two-dissection give the case `8 * n + 6`; the odd-argument
congruence gives exponent zero, and `PD₂(4m) ≡ PD₂(m) (mod 4)` reduces the exponent by two.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 1.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "S₄" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "F" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)
local notation "E" => red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n)))
local notation "σ" => expand 2 two_ne_zero (R := ZMod 4)

private theorem twice_euler_power (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    2 * F k ^ (2 * m) = 2 * F (2 * k) ^ m := by
  ext n
  simp only [← map_pow, coeff_ofNat_mul, coeff_map, Int.coe_castRingHom]
  rw [← Int.cast_ofNat, ← Int.cast_mul, ← Int.cast_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mpr
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 m
    Nat.prime_two hk (by decide) hm (by decide) n
  simpa [mul_comm k] using (h.mul_left' (c := 2))

private theorem count_eight_mul_add_six (n : ℕ) :
    oddDesignatedSummandsCount (8 * n + 6) ≡ 0 [ZMOD 4] := by
  have hu (k : ℕ) (hk : 0 < k) : IsUnit (F k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct hk, map_one]
    exact isUnit_one
  have hx (k : ℕ) (hk : k ≠ 0) : σ (F k) = F (2 * k) := by
    rw [← map_expand, expand_qEulerProduct 2 k two_ne_zero hk]
  have he := congrArg red oddDesignatedSummandsCount_two_dissection.1
  have hg := congrArg (fun H : ℤ⟦X⟧ => red H ^ 2)
    oddDesignatedSummandsCount_generatingFunction
  simp only [map_mul, map_pow] at he hg
  have hsq : E = G ^ 2 := by
    apply ((((hu 1 (by decide)).pow 2).mul ((hu 3 (by decide)).pow 2)).mul
      ((hu 12 (by decide)).pow 2)).mul_left_cancel
    calc
      _ = F 4 ^ 2 * F 6 ^ 4 := he
      _ = _ := by linear_combination -hg
  have h₁ : F 1 ^ 8 = F 4 ^ 2 :=
    (map_qEulerProduct_pow_mul_four_zmod_four 1 2 (by decide)).trans
      (map_qEulerProduct_pow_mul_four_zmod_four 2 1 (by decide))
  have h₆ : F 6 ^ 4 = F 12 ^ 2 :=
    map_qEulerProduct_pow_mul_four_zmod_four 6 1 (by decide)
  have heuler : F 3 ^ 2 * E = F 1 ^ 6 := by
    apply (((hu 1 (by decide)).pow 2).mul ((hu 12 (by decide)).pow 2)).mul_left_cancel
    calc
      _ = F 4 ^ 2 * F 6 ^ 4 := by linear_combination he
      _ = _ := by rw [← h₁, h₆]; ring
  have hsplit : G = σ E + X * σ (F 6 ^ 2) := by
    have h := congrArg σ heuler
    simp only [map_mul, map_pow, hx 3 (by decide), hx 1 (by decide)] at h
    apply ((hu 6 (by decide)).pow 2).mul_left_cancel
    rw [oddDesignatedSummandsCount_generatingFunction_mod_four, mul_add, h]
    simp only [map_pow, hx 6 (by decide)]
    ring
  have htwice : 2 * E * F 6 ^ 2 = 2 * F 2 ^ 3 * F 6 := by
    have h₃ := twice_euler_power 3 1 (by decide) (by decide)
    have h₁' := twice_euler_power 1 3 (by decide) (by decide)
    simp only [Nat.reduceMul, pow_one] at h₃ h₁'
    apply ((hu 3 (by decide)).pow 2).mul_left_cancel
    linear_combination (2 * F 6 ^ 2) * heuler + F 6 ^ 2 * h₁' -
      (F 2 ^ 3 * F 6) * h₃
  have hsquare : E = σ (E ^ 2 + X * F 12 ^ 2) + X * σ (2 * E * F 6 ^ 2) := by
    calc
      E = G ^ 2 := hsq
      _ = (σ E + X * σ (F 6 ^ 2)) ^ 2 := congrArg (· ^ 2) hsplit
      _ = _ := by
        simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, hx 6 (by decide),
          hx 12 (by decide)]
        rw [← map_qEulerProduct_pow_mul_four_zmod_four 12 1 (by decide)]
        ring
  have hz : coeff (2 * n + 1) (2 * E * F 6 ^ 2) = 0 := by
    rw [htwice]
    have hex : 2 * F 2 ^ 3 * F 6 = σ (2 * F 1 ^ 3 * F 3) := by
      simp only [map_mul, map_pow, map_ofNat, hx 1 (by decide), hx 3 (by decide)]
    rw [hex, coeff_expand_of_not_dvd _ _ _ (by omega)]
  have hc := congrArg (coeff (2 * (2 * n + 1) + 1)) hsquare
  rw [map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add,
    ← pow_one (X : S₄), coeff_X_pow_mul, coeff_expand_mul, hz] at hc
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  simpa only [coeff_map, Int.coe_castRingHom, coeff_mk,
    show 2 * (2 * (2 * n + 1) + 1) = 8 * n + 6 by omega, Int.cast_zero] using hc

@[expose] public section

/-- **$\mathrm{PD}_2(2^\alpha (4n + 3))$ is divisible by 4.** Write $\mathrm{PD}_2(m)$ for the
number of partitions of $m$ with designated summands in which every part is odd. For all natural
numbers $\alpha$ and $n$, $\mathrm{PD}_2(2^\alpha (4n + 3)) \equiv 0 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 1
(`integers-2024-A16-thm-1`). -/
public theorem oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three (α n : ℕ) :
    oddDesignatedSummandsCount (2 ^ α * (4 * n + 3)) ≡ 0 [ZMOD 4] := by
  induction α using Nat.twoStepInduction with
  | zero => simpa using (oddDesignatedSummandsCount_odd_args_mod_four n).1
  | one =>
    simpa only [pow_one, show 2 * (4 * n + 3) = 8 * n + 6 by omega]
      using count_eight_mul_add_six n
  | more α ih _ =>
    have h := (oddDesignatedSummandsCount_four_mul_mod_four
      (2 ^ α * (4 * n + 3))).trans ih
    simpa only [pow_add, pow_two, show 2 * 2 = 4 by rfl, mul_assoc, mul_comm, mul_left_comm]
      using h

end

end MetaMathlibExt
