/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence


/-!
# Overpartitions into odd parts from overpartitions and squares

The odd-part overpartition series is the unrestricted overpartition series times the
square theta series at `-X²`. Comparing coefficients gives
`MetaMathlibExt.overpartitionOdd_eq_sum_overpartition_square`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 8 (`integers-2026-A60-thm-8`).
-/

namespace MetaMathlibExt

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma odd_series_eq_overpartition_mul_theta :
    overpartitionOddPartsSeries = Nat.Partition.genFun (fun _ _ => (2 : ℤ)) *
      expand 2 two_ne_zero (rescale (-1 : ℤ)
        squareThetaSeries) := by
  let G := Nat.Partition.genFun (fun _ _ => (2 : ℤ))
  let H := expand 2 two_ne_zero (rescale (-1 : ℤ)
    squareThetaSeries)
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have hO : qEulerProduct 1 * overpartitionOddPartsSeries = qEulerProduct 2 * D := by
    simpa only [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero] using
      pentagonal_mul_overpartitionOddPartsSeries hD
  have hD' := oddDistinctParts_mul_euler hD
  have hG : G * qEulerProduct 1 ^ 2 = qEulerProduct 2 := by
    simpa only [G, qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero] using
      overpartition_genFun_mul_pentagonalSeries_sq
  have hG₂ : expand 2 two_ne_zero G * qEulerProduct 2 ^ 2 = qEulerProduct 4 := by
    have h := congrArg (expand 2 two_ne_zero (R := ℤ)) hG
    simpa only [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero, mul_one] using h
  have hInv : H * expand 2 two_ne_zero G = 1 := by
    have h := congrArg (rescale (-1 : ℤ))
      overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    simp only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one,
      RingHom.id_apply, map_one] at h
    simpa only [map_mul, map_one] using congrArg (expand 2 two_ne_zero (R := ℤ)) h
  have hH : H * qEulerProduct 4 = qEulerProduct 2 ^ 2 := by
    rw [← hG₂, ← mul_assoc, hInv, one_mul]
  have hne : qEulerProduct 1 ^ 2 * qEulerProduct 4 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [map_mul, map_pow, constantCoeff_qEulerProduct] at hc
  apply mul_right_cancel₀ hne
  change overpartitionOddPartsSeries * (qEulerProduct 1 ^ 2 * qEulerProduct 4) =
    (G * H) * (qEulerProduct 1 ^ 2 * qEulerProduct 4)
  calc
    _ = (qEulerProduct 1 * overpartitionOddPartsSeries) *
        (qEulerProduct 1 * qEulerProduct 4) := by ring
    _ = qEulerProduct 2 * (D * (qEulerProduct 1 * qEulerProduct 4)) := by rw [hO]; ring
    _ = qEulerProduct 2 ^ 3 := by rw [hD']; ring
    _ = (G * qEulerProduct 1 ^ 2) * (H * qEulerProduct 4) := by rw [hG, hH]; ring
    _ = _ := by ring

private lemma coeff_twisted_theta (n i : ℕ) (hi : i ≤ n) :
    (expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)).coeff i =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if 2 * k.natAbs ^ 2 = i then (-1 : ℤ) ^ k.natAbs else 0 := by
  classical
  by_cases hd : 2 ∣ i
  · obtain ⟨j, rfl⟩ := hd
    rw [coeff_expand_mul, coeff_rescale, squareThetaSeries, coeff_mk]
    have hsign (k : ℤ) (hk : k ^ 2 = (j : ℤ)) :
        (-1 : ℤ) ^ j = (-1 : ℤ) ^ k.natAbs := by
      have hsq : k.natAbs ^ 2 = j := by
        exact_mod_cast (Int.natAbs_sq k).trans hk
      rw [← hsq]
      apply neg_one_pow_congr
      simp [sq, parity_simps]
    have he (k : ℤ) : 2 * k.natAbs ^ 2 = 2 * j ↔ k ^ 2 = (j : ℤ) := by
      rw [Nat.mul_left_cancel_iff (by decide : 0 < 2), ← Int.natAbs_sq k,
        ← Nat.cast_pow, Nat.cast_inj]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    simp only [Nat.cast_one, mul_one, Finset.sum_filter]
    have hj : j ≤ n := by omega
    calc
      _ = ∑ k ∈ Finset.Icc (-(j : ℤ)) j,
          if k ^ 2 = (j : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ^ 2 = (j : ℤ)
        · simp [hk, hsign k hk]
        · simp [hk]
      _ = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          if k ^ 2 = (j : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
        apply Finset.sum_subset
        · intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          exact ⟨by omega, by omega⟩
        · intro k _ hk
          refine ite_eq_right fun hs => hk ?_
          have hp := Int.le_self_sq k
          have hm := Int.le_self_sq (-k)
          simp only [neg_sq, hs] at hp hm
          exact Finset.mem_Icc.mpr ⟨by omega, hp⟩
      _ = _ := by simp only [he]
  · rw [coeff_expand_of_not_dvd _ _ _ hd]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k _
    refine ite_eq_right fun hk => hd ?_
    exact ⟨k.natAbs ^ 2, hk.symm⟩

/-- **Overpartitions into odd parts from overpartitions and squares.** Let $\mathrm{po}(m)$
be the number of overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of
overpartitions of $m$. For every natural number $n$,
$\mathrm{po}(n) = \sum_k (-1)^k \, \overline{p}(n - 2k^2)$, the sum running over the
integers $k$ with $2k^2 \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$:
$\mathrm{po}(1) = 2$ but $p(1) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 8 (`integers-2026-A60-thm-8`). -/
public theorem overpartitionOdd_eq_sum_overpartition_square (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => 2 * k ^ 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * (Nat.card (Nat.Overpartition (n - (2 * k ^ 2).toNat)) : ℤ)
    := by
  classical
  let e (k : ℤ) := 2 * k.natAbs ^ 2
  have he (k : ℤ) : (e k : ℤ) = 2 * k ^ 2 := by
    simp [e]
  simp only [← he, Int.ofNat_le]
  rw [← coeff_overpartitionOddPartsSeries, odd_series_eq_overpartition_mul_theta, mul_comm,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if e k = i then (-1 : ℤ) ^ k.natAbs *
          (Nat.card (Nat.Overpartition (n - i)) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_twisted_theta n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        ← overpartition_card_eq_coeff_genFun, Finset.sum_mul]
      simp only [ite_mul, zero_mul, e]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : e k ≤ n
      · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem (e k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hk ?_
        exact h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi)

end MetaMathlibExt
