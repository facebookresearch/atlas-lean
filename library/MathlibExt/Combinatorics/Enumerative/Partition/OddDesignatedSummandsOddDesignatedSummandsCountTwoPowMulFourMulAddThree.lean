/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix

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
      using oddDesignatedSummandsCount_eight_mul_add_six n
  | more α ih _ =>
    have h := (oddDesignatedSummandsCount_four_mul_mod_four
      (2 ^ α * (4 * n + 3))).trans ih
    simpa only [pow_add, pow_two, show 2 * 2 = 4 by rfl, mul_assoc, mul_comm, mul_left_comm]
      using h

end

end MetaMathlibExt
