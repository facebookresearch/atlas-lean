/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.PendInternalCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountInfiniteFamily
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection
public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF3CubeDivF1Sub

/-!
# Infinite family of congruences modulo three for PEND partitions

`pendCount_infinite_family` proves Sellers' Theorem 6 by iterating the internal PEND
congruence from the progression `27 * n + 19`.
-/

namespace MetaMathlibExt

section Helpers

/-- The index of the PEND progression at level `a`. -/
private def pendFamilyIndex (a n : ℕ) : ℕ :=
  3 ^ (2 * a + 1) * n + (17 * 3 ^ (2 * a) - 1) / 8

private lemma pendPower_succ (a : ℕ) : 3 ^ (2 * (a + 1)) = 9 * 3 ^ (2 * a) := by
  rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
  exact Nat.mul_comm _ _

/-- The offset in the progression is an exact quotient by eight. -/
private lemma pendOffset_exact (a : ℕ) :
    8 * ((17 * 3 ^ (2 * a) - 1) / 8) + 1 = 17 * 3 ^ (2 * a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pendPower_succ]
    omega

private lemma pendFamilyIndex_succ (a n : ℕ) :
    pendFamilyIndex (a + 1) n = 9 * pendFamilyIndex a n + 1 := by
  have hscale : 3 ^ (2 * (a + 1) + 1) * n = 9 * (3 ^ (2 * a + 1) * n) := by
    simp only [pow_succ _ (2 * (a + 1)), pow_succ _ (2 * a), pendPower_succ, Nat.mul_assoc]
  have ha := pendOffset_exact a
  have hb := pendOffset_exact (a + 1)
  rw [pendPower_succ] at hb
  unfold pendFamilyIndex
  rw [hscale, pendPower_succ]
  omega

end Helpers

@[expose] public section

/-- **Infinite family of congruences modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be
the number of PEND partitions of $m$. For all natural numbers $\alpha \ge 1$ and $n$,
$\mathrm{pend}\left(3^{2\alpha+1} n + (17 \cdot 3^{2\alpha} - 1)/8\right) \equiv 0 \pmod{3}$.

The division by $8$ is exact, since $3^{2\alpha} \equiv 1 \pmod{8}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 6 (`jis-2024-24.4.7-thm-6`). -/
public theorem pendCount_infinite_family (α n : ℕ) (hα : 1 ≤ α) :
    pendCount (3 ^ (2 * α + 1) * n + (17 * 3 ^ (2 * α) - 1) / 8) ≡ 0 [MOD 3] := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  change pendCount (pendFamilyIndex (a + 1) n) ≡ 0 [MOD 3]
  clear hα
  induction a with
  | zero => exact pendCount_twentySeven_mul_add_nineteen n
  | succ a ih =>
    let j := pendFamilyIndex a n
    have hprev : 3 * (3 * j) + 1 = pendFamilyIndex (a + 1) n := by
      rw [pendFamilyIndex_succ]
      change 3 * (3 * j) + 1 = 9 * j + 1
      omega
    have hnext : pendFamilyIndex (a + 1 + 1) n = 27 * (3 * j) + 10 := by
      rw [pendFamilyIndex_succ (a + 1), ← hprev]
      omega
    have h := pendCount_internal_congruence (3 * j)
    rw [hprev] at h
    rw [hnext]
    exact h.trans ih

end

end MetaMathlibExt
