/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Enumerative.Partition.PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24Progressions

/-!
# A power-of-five congruence modulo 24 for partitions with distinct even parts

Proves `partitionsEvenPartsDistinct_mod24_five_power`, which relates the counts of partitions with
distinct even parts at `9 n + 7` and at `9 · 5^(2k) n + (57 · 5^(2k) - 1) / 8` modulo `24`, for
natural numbers `n` and `k ≥ 1`. The proof iterates `k` times a step from `N` to `25 N + 3` that
keeps the count modulo `24`.

## References

Hemjyoti Nath, *New Congruences for Partitions Where the Even Parts Are Distinct*, INTEGERS 24
(2024), Article A79, Theorem 1.1 (not read; unverified).
-/

namespace MetaMathlibExt

open PartitionsEvenPartsDistinctMod24Aux

-- The roots of each representation of `8 (25 N + 3) + 1 = 25 (8 N + 1)` as an odd square plus `32`
-- times a positive square are divisible by `5`, so the terms at `N` and at `25 N + 3` correspond.
private theorem pairSum_scale (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N, pairTerm p =
      ∑ p ∈ Finset.antidiagonal (25 * N + 3), pairTerm p := by
  refine Finset.sum_bij_ne_zero (fun p _ _ => (25 * p.1 + 3, 25 * p.2)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.mem_antidiagonal] at hp ⊢
    dsimp
    omega
  · rintro ⟨i, j⟩ _ _ ⟨i', j'⟩ _ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · intro p hp hne
    obtain ⟨k, m, hm, hi, hj⟩ := pairTerm_ne p hne
    rw [Finset.mem_antidiagonal] at hp
    have hd : 5 ∣ (2 * k + 1) ^ 2 + 32 * m ^ 2 := by
      exact ⟨5 * (8 * N + 1), by linarith⟩
    obtain ⟨hk, ⟨b, hb⟩⟩ := five_dvd_of_sq_add _ _ hd
    have hka : k = 5 * (k / 5) + 2 := by omega
    have hs : 8 * p.1 + 1 = 25 * (2 * (k / 5) + 1) ^ 2 := by
      rw [hi, show 2 * k + 1 = 5 * (2 * (k / 5) + 1) by omega]; ring
    have hja : p.2 = 25 * (4 * b ^ 2) := by rw [hj, hb]; ring
    have hia : 8 * (p.1 / 25) + 1 = (2 * (k / 5) + 1) ^ 2 := by
      have he : (2 * (k / 5) + 1) ^ 2 = 8 * (k / 5 * (k / 5 + 1) / 2) + 1 := by
        have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (k / 5)).two_dvd
        nlinarith
      omega
    refine ⟨(p.1 / 25, 4 * b ^ 2), Finset.mem_antidiagonal.mpr (by dsimp; omega), ?_, ?_⟩
    · rw [pairTerm_one _ (k / 5) b (by omega) hia rfl]; exact one_ne_zero
    · exact Prod.ext (by dsimp; omega) hja.symm
  · intro p _ hne
    obtain ⟨k, m, hm, hi, hj⟩ := pairTerm_ne p hne
    rw [pairTerm_one p k m hm hi hj]
    exact (pairTerm_one _ (5 * k + 2) (5 * m) (by omega) (by dsimp; nlinarith)
      (by dsimp; rw [hj]; ring)).symm

-- One step keeps the count modulo `24`: modulo `3` both counts vanish, and modulo `8` both are `4`
-- times integers of the same parity.
private theorem ped_step (n : ℕ) :
    Nat.ModEq 24 (distinctEvenPartsCount (9 * n + 7))
      (distinctEvenPartsCount (25 * (9 * n + 7) + 3)) := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 8)).mp
  constructor
  · rw [show 25 * (9 * n + 7) + 3 = 9 * (25 * n + 19) + 7 by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (three_dvd_ped n)).trans
      (Nat.modEq_zero_iff_dvd.mpr (three_dvd_ped (25 * n + 19))).symm
  · obtain ⟨x, hx, hx'⟩ := ped_four (9 * n + 7) (by omega)
    obtain ⟨y, hy, hy'⟩ := ped_four (25 * (9 * n + 7) + 3) (by omega)
    have he : ((y - x : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hx', hy', pairSum_scale (9 * n + 7), sub_self]
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
    exact Nat.modEq_iff_dvd.mpr ⟨d, by push_cast; omega⟩

@[expose] public section

/--
**Power-of-five congruence modulo 24 for partitions with distinct even parts.** Write
$\mathrm{ped}(m)$ for the number of partitions of $m$ in which the even parts are distinct (odd
parts may repeat). For all natural numbers $k \ge 1$ and $n$,

$$
\mathrm{ped}(9n+7) \equiv \mathrm{ped}\left(9 \cdot 5^{2k} n + \frac{57 \cdot 5^{2k} - 1}{8}\right)
  \pmod{24}.
$$

The quotient is exact, since $57 \cdot 5^{2k} - 1$ is divisible by $8$.

Source: Hemjyoti Nath, *New Congruences for Partitions Where the Even Parts Are Distinct*, INTEGERS
24 (2024), Article A79, Theorem 1.1.
-/
public theorem partitionsEvenPartsDistinct_mod24_five_power
    (k n : ℕ) (hk : 1 ≤ k) :
    Nat.ModEq 24 (distinctEvenPartsCount (9 * n + 7))
      (distinctEvenPartsCount
        (9 * 5 ^ (2 * k) * n + (57 * 5 ^ (2 * k) - 1) / 8)) := by
  have iter : ∃ t : ℕ, 8 * (9 * t + 7) + 1 = 5 ^ (2 * k) * (72 * n + 57) ∧
      Nat.ModEq 24 (distinctEvenPartsCount (9 * n + 7)) (distinctEvenPartsCount (9 * t + 7)) := by
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨25 * n + 19, by ring, ?_⟩
      simpa only [show 25 * (9 * n + 7) + 3 = 9 * (25 * n + 19) + 7 by ring] using ped_step n
    | succ j _ ih =>
      obtain ⟨t, ht, hmod⟩ := ih
      refine ⟨25 * t + 19, ?_, hmod.trans ?_⟩
      · rw [Nat.mul_succ 2 j, pow_add, mul_right_comm (5 ^ (2 * j)) (5 ^ 2), ← ht]
        ring
      · simpa only [show 25 * (9 * t + 7) + 3 = 9 * (25 * t + 19) + 7 by ring] using ped_step t
  obtain ⟨t, ht, hmod⟩ := iter
  have he : 8 * (9 * t + 7) + 1 = 8 * (9 * 5 ^ (2 * k) * n) + 57 * 5 ^ (2 * k) := by
    rw [ht]; ring
  rw [show 9 * 5 ^ (2 * k) * n + (57 * 5 ^ (2 * k) - 1) / 8 = 9 * t + 7 by omega]
  exact hmod

end

end MetaMathlibExt
