/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# The 4-dissection of odd designated-summand partition counts

The reciprocal dissections of `f₁ * f₃` and `f₁⁴` split the two subseries from
`oddDesignatedSummandsCount_two_dissection` once more. Extracting even and odd coefficients
and cancelling Euler products gives `oddDesignatedSummandsCount_four_dissection`.

Statements from James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 4.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct
local notation "σ" => expand 2 two_ne_zero

private lemma extract_two (g : ℕ → ℤ) (D U V : ℤ⟦X⟧)
    (h : σ D * PowerSeries.mk g = σ U + X * σ V) :
    D * PowerSeries.mk (fun n => g (2 * n)) = U ∧
      D * PowerSeries.mk (fun n => g (2 * n + 1)) = V := by
  let E := PowerSeries.mk (fun n => g (2 * n))
  let O := PowerSeries.mk (fun n => g (2 * n + 1))
  have hs : PowerSeries.mk g = σ E + X * σ O := by
    ext n
    cases n with
    | zero => simp [E, O]
    | succ n =>
      simp only [map_add, coeff_succ_X_mul, coeff_expand, coeff_mk, E, O]
      by_cases hn : 2 ∣ n
      · have hsn : ¬2 ∣ n + 1 := by omega
        simp only [hn, hsn, ite_true, ite_false, zero_add]
        congr 1
        omega
      · have hsn : 2 ∣ n + 1 := by omega
        simp only [hn, hsn, ite_true, ite_false, add_zero]
        congr 1
        omega
  have hp : σ (D * E) + X * σ (D * O) = σ U + X * σ V := by
    rw [hs, mul_add] at h
    simpa only [map_mul, mul_left_comm _ X, mul_assoc] using h
  constructor
  · ext n
    have hc := congrArg (coeff (2 * n)) hp
    simp only [map_add, coeff_expand_mul] at hc
    cases n with
    | zero => simpa only [Nat.mul_zero, coeff_zero_X_mul, add_zero] using hc
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
        coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero, add_zero] at hc
      exact hc
  · ext n
    have hn : ¬2 ∣ 2 * n + 1 := by omega
    simpa only [map_add, coeff_expand_of_not_dvd 2 two_ne_zero _ hn, coeff_succ_X_mul,
      coeff_expand_mul, zero_add] using congrArg (coeff (2 * n + 1)) hp

/-- **The 4-dissection of the generating function of $PD_2$.** Let
$f_k = \prod_{m \ge 1} (1 - q^{km})$ in the ring of integer power series in $q$, and let $PD_2(n)$
be the number of partitions of $n$ with designated summands in which every part is odd. Then
$f_1^8 f_3^4 f_4^4 f_6^4 f_{12}^4 \sum_{n \ge 0} PD_2(4n) q^n =
f_1^4 f_4^8 f_6^{12} + q f_2^{12} f_3^4 f_{12}^8$,
$f_1^8 f_3^2 f_4^4 \sum_{n \ge 0} PD_2(4n + 1) q^n = f_2^{12} f_6^2$,
$f_1^6 f_3^2 \sum_{n \ge 0} PD_2(4n + 2) q^n = 2 f_2^6 f_6^2$, and
$f_1^4 f_3^2 \sum_{n \ge 0} PD_2(4n + 3) q^n = 4 f_4^4 f_6^2$.

Since every $f_k$ with $k \ge 1$ is invertible, these are the source's quotient formulas for the
four generating functions $\sum_{n \ge 0} PD_2(4n + r) q^n$, $r = 0, 1, 2, 3$, with denominators
cleared.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 4
(`integers-2024-A16-thm-4`). -/
public theorem oddDesignatedSummandsCount_four_dissection :
    𝔣 1 ^ 8 * 𝔣 3 ^ 4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 4 * 𝔣 12 ^ 4 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (4 * n)) =
      𝔣 1 ^ 4 * 𝔣 4 ^ 8 * 𝔣 6 ^ 12 + X * 𝔣 2 ^ 12 * 𝔣 3 ^ 4 * 𝔣 12 ^ 8 ∧
    𝔣 1 ^ 8 * 𝔣 3 ^ 2 * 𝔣 4 ^ 4 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (4 * n + 1)) =
      𝔣 2 ^ 12 * 𝔣 6 ^ 2 ∧
    𝔣 1 ^ 6 * 𝔣 3 ^ 2 * PowerSeries.mk (fun n => oddDesignatedSummandsCount (4 * n + 2)) =
      2 * 𝔣 2 ^ 6 * 𝔣 6 ^ 2 ∧
    𝔣 1 ^ 4 * 𝔣 3 ^ 2 * PowerSeries.mk (fun n => oddDesignatedSummandsCount (4 * n + 3)) =
      4 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 := by
  let E := PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n))
  let O := PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))
  have he : σ (𝔣 1 ^ 8 * 𝔣 2 ^ 2 * 𝔣 3 ^ 8 * 𝔣 4 ^ 4 * 𝔣 6 ^ 4 * 𝔣 12 ^ 4) * E =
      σ (𝔣 1 ^ 4 * 𝔣 2 ^ 2 * 𝔣 3 ^ 4 * 𝔣 4 ^ 8 * 𝔣 6 ^ 12 +
        X * 𝔣 2 ^ 14 * 𝔣 3 ^ 8 * 𝔣 12 ^ 8) +
      X * σ (2 * 𝔣 1 ^ 2 * 𝔣 2 ^ 8 * 𝔣 3 ^ 6 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6 * 𝔣 12 ^ 4) := by
    simp (disch := decide) only [map_mul, map_pow, map_add, map_ofNat, expand_X,
      expand_qEulerProduct, Nat.reduceMul]
    have hg : 𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2 * E = 𝔣 4 ^ 2 * 𝔣 6 ^ 4 :=
      oddDesignatedSummandsCount_two_dissection.1
    have hr := congrArg (fun z : ℤ⟦X⟧ => z ^ 2) one_div_f1_f3_two_dissection
    linear_combination (𝔣 12 ^ 2 * E) * hr +
      (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * 𝔣 12 ^ 6 + X * 𝔣 4 ^ 6 * 𝔣 6 ^ 2 * 𝔣 24 ^ 4) ^ 2 * hg
  have ho : σ (𝔣 1 ^ 14 * 𝔣 2 ^ 2 * 𝔣 3 ^ 2 * 𝔣 4 ^ 4) * O =
      σ (𝔣 1 ^ 6 * 𝔣 2 ^ 14 * 𝔣 6 ^ 2) +
        X * σ (4 * 𝔣 1 ^ 10 * 𝔣 2 ^ 2 * 𝔣 4 ^ 8 * 𝔣 6 ^ 2) := by
    simp (disch := decide) only [map_mul, map_pow, map_ofNat, expand_qEulerProduct,
      Nat.reduceMul]
    have hg : 𝔣 1 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * O = 𝔣 2 ^ 6 * 𝔣 12 ^ 2 :=
      oddDesignatedSummandsCount_two_dissection.2
    linear_combination (𝔣 4 ^ 2 * 𝔣 6 ^ 2 * O) *
        one_div_f1_pow_four_eight_twelve_two_dissection.1 +
      (𝔣 4 ^ 14 + 4 * X * 𝔣 2 ^ 4 * 𝔣 4 ^ 2 * 𝔣 8 ^ 8) * hg
  obtain ⟨h₀, h₂⟩ := extract_two (fun n => oddDesignatedSummandsCount (2 * n)) _ _ _ he
  obtain ⟨h₁, h₃⟩ := extract_two (fun n => oddDesignatedSummandsCount (2 * n + 1)) _ _ _ ho
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd]
    at h₀ h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : IsUnit (𝔣 2 ^ 2 * 𝔣 3 ^ 4) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    apply hu.mul_right_cancel
    linear_combination h₀
  · have hu : IsUnit (𝔣 1 ^ 6 * 𝔣 2 ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    apply hu.mul_right_cancel
    linear_combination h₁
  · have hu : IsUnit (𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 3 ^ 6 * 𝔣 4 ^ 4 * 𝔣 6 ^ 4 * 𝔣 12 ^ 4) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    apply hu.mul_right_cancel
    linear_combination h₂
  · have hu : IsUnit (𝔣 1 ^ 10 * 𝔣 2 ^ 2 * 𝔣 4 ^ 4) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    apply hu.mul_right_cancel
    linear_combination h₃

end

end MetaMathlibExt
