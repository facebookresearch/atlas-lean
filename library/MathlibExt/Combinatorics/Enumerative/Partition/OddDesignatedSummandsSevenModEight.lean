/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModEight
import Mathlib.Tactic.Ring

/-! # Odd designated-summand partitions of integers congruent to seven modulo eight

The four-dissection gives a series for the indices $4n+3$. Modulo eight it is a series in
$q^2$, so its odd-indexed coefficients vanish. This is the argument of
[Sellers, Theorem 9, p. 10](https://math.colgate.edu/~integers/y16/y16.pdf#page=10).
-/

namespace MetaMathlibExt

open OddDesignatedSummandsModEight

open PowerSeries
local notation "S" => (ZMod 8)⟦X⟧
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)

private lemma fourThreeSeries :
    countSeries 4 3 = σ (4 * (eulerUnit 1 : S) ^ 6 * (eulerUnit 3 : S)) := by
  let D : S := (eulerUnit 1 : S) ^ 4 * (eulerUnit 3 : S) ^ 2
  have base : D * countSeries 4 3 = 4 * (eulerUnit 4 : S) ^ 4 * (eulerUnit 6 : S) ^ 2 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8)))
      oddDesignatedSummandsCount_four_dissection.2.2.2
    simpa only [D, countSeries, eulerUnit_val 1 (by decide), eulerUnit_val 3 (by decide),
      eulerUnit_val 4 (by decide), eulerUnit_val 6 (by decide), map_mul, map_pow, map_ofNat] using h
  let red := reduce 2 (by decide)
  have sq (k : ℕ) (hk : 0 < k) : red (eulerUnit k : S) ^ 2 = red (eulerUnit (2 * k) : S) := by
    exact congrArg (fun u : (ZMod 2)⟦X⟧ˣ ↦ (u : (ZMod 2)⟦X⟧)) (eulerUnit_sq_mod_two k hk)
  have swap : 4 * (D * (eulerUnit 2 : S) ^ 6 * (eulerUnit 6 : S)) =
      4 * ((eulerUnit 4 : S) ^ 4 * (eulerUnit 6 : S) ^ 2) := by
    apply four_mul_eq_of_reduce_two_eq
    change red _ = red _
    simp only [D, map_mul, map_pow]
    have h₁ := sq 1 (by decide); have h₂ := sq 2 (by decide); have h₃ := sq 3 (by decide)
    norm_num only at h₁ h₂ h₃
    rw [show red (eulerUnit 1 : S) ^ 4 = (red (eulerUnit 1 : S) ^ 2) ^ 2 by ring, h₁, h₃, ← h₂]
    ring
  have unitD : IsUnit D := ((eulerUnit 1).isUnit.pow 4).mul ((eulerUnit 3).isUnit.pow 2)
  apply unitD.mul_left_cancel
  rw [base, map_mul, map_mul, map_ofNat, map_pow, expand_eulerUnit_val 1 (by decide),
    expand_eulerUnit_val 3 (by decide)]
  simpa only [Nat.reduceMul, mul_assoc, mul_left_comm, mul_comm] using swap.symm

/-- **$PD_2(8n+7)$ is divisible by 8.** Let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(8n + 7) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 9
(`integers-2024-A16-thm-9`). -/
public theorem oddDesignatedSummandsCount_eight_mul_add_seven (n : ℕ) :
    oddDesignatedSummandsCount (8 * n + 7) ≡ 0 [ZMOD 8] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  have h := congrArg (coeff (2 * n + 1)) fourThreeSeries
  rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at h
  simpa only [countSeries, coeff_map, Int.coe_castRingHom, coeff_mk, Int.cast_zero,
    show 4 * (2 * n + 1) + 3 = 8 * n + 7 by omega] using h

end MetaMathlibExt
