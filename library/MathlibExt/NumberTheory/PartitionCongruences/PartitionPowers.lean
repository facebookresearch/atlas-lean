/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.ProgressionSeries
public import MathlibExt.NumberTheory.PartitionCongruences.FiniteBase
import Mathlib.Tactic

/-!
# Prime powers dividing ordinary partition numbers

Remove the remaining Euler factor over the local coefficient ring.
The displacement identity puts every index with `24 n ≡ 1` in the
progression. At integer coefficients the local divisibility gives
ordinary divisibility.
-/

open MetaMathlibExt PowerSeries UpperHalfPlane

namespace MathlibExt.PartitionCongruences

variable {p k n : ℕ} [Fact p.Prime]

private theorem progression_multiple {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}
    (hs : Twist p) (hb : Base p F) (h : Family (integral p) p F A) (hk : 1 ≤ k)
    (i : ℕ) : Multiple p (exponent p k) (coeff i (progression p k)) := by
  let d := if k % 2 = 0 then pentagonalSeries ℂ else expand p (NeZero.ne _) (pentagonalSeries ℂ)
  have hd : d ∈ seriesOver (integral p) := by
    unfold d
    split
    · exact euler_integral
    · exact expand_integral _ euler_integral
  have hc : constantCoeff d = 1 := by unfold d; split <;> simp [euler_lead]
  have he : iterateSeries p k * d⁻¹ = progression p k := by
    rw [show iterateSeries p k = d * progression p k from iterate_eq k, mul_comm d,
      mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [hc]), mul_one]
  rw [← he, coeff_mul]
  refine Multiple.sum fun j _ ↦ (iterate_multiple hs hb h hk j.1).mul (l := 0) ?_
  exact Multiple.zero_iff.mpr (mem_seriesOver.mp (inverse_integral hd hc) j.2)

private theorem partition_dvd {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}
    (hs : Twist p) (hb : Base p F) (h : Family (integral p) p F A) (hk : 1 ≤ k)
    (hn : 24 * n ≡ 1 [MOD p ^ k]) : p ^ exponent p k ∣ partitionFunction n := by
  have hd : p ^ k ∣ n + displacement p k := by
    apply (Nat.coprime_of_mul_modEq_one n hn).symm.dvd_of_dvd_mul_left
    rw [Nat.modEq_zero_iff_dvd.symm, mul_add]
    refine (hn.add_right _).trans ?_
    rw [add_comm, displacement_eq hs, Nat.modEq_zero_iff_dvd]
    exact pow_dvd_pow p (Nat.le_add_right _ _)
  obtain ⟨i, hi⟩ := hd
  have hm := progression_multiple hs hb h hk i
  rw [progression, coeff_mk, ← hi, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at hm
  exact hm.nat_dvd

attribute [local instance] primeFive primeSeven Packed.primeEleven

omit [Fact p.Prime] in
/-- For a prime `p` equal to five, seven or eleven, and positive
`k`, the number of partitions of any `n` with `24 n ≡ 1` modulo
`p^k` is divisible by `p^k` at five and eleven, and by
`p^(k / 2 + 1)` at seven. -/
public theorem ramanujan_powers (hp : Supported p) (hk : 1 ≤ k)
    (hn : 24 * n ≡ 1 [MOD p ^ k]) : p ^ exponent p k ∣ partitionFunction n := by
  rcases hp with rfl | rfl | rfl
  · exact partition_dvd twists.1 base_five (family_five _) hk hn
  · exact partition_dvd twists.2.1 base_seven (family_seven _) hk hn
  · obtain ⟨_, _, h, hb⟩ := base_eleven
    exact partition_dvd twists.2.2 hb h hk hn

end MathlibExt.PartitionCongruences
