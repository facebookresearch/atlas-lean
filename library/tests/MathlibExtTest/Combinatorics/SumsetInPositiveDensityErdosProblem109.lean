/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109

/-!
# Tests for the Erdős sumset conjecture

The theorem is applied to the odd numbers and to a set of positive upper density with gaps of
unbounded length. The powers of two form an infinite set that contains no sumset of two infinite
sets, so by the theorem their upper density is not positive.
-/

namespace MathlibExtTest.Combinatorics.SumsetInPositiveDensityErdosProblem109

open Filter Pointwise
open MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted

/-- A set with at least `N / 2` elements below arbitrarily large `N` has positive upper density. -/
private lemma upperDensity_pos {A : Set ℕ}
    (h : ∀ M, ∃ N ≥ M, 0 < N ∧ N ≤ 2 * (A ∩ Set.Iio N).ncard) : 0 < A.upperDensity := by
  have hfreq : ∃ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ A.partialDensity Set.univ N := by
    refine frequently_atTop.2 fun M => ?_
    obtain ⟨N, hMN, hN, hcard⟩ := h M
    refine ⟨N, hMN, ?_⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hcard' : (N : ℝ) ≤ 2 * (A ∩ Set.Iio N).ncard := by exact_mod_cast hcard
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
    rw [le_div_iff₀ hN']
    linarith
  exact one_half_pos.trans_le (le_limsup_of_frequently_le hfreq
    (isBoundedUnder_of ⟨1, fun N => Set.partialDensity_le_one A Set.univ N⟩))

private lemma odd_upperDensity_pos : 0 < {n : ℕ | Odd n}.upperDensity := by
  refine upperDensity_pos fun M => ⟨2 * (M + 1), by omega, by omega, ?_⟩
  have hsub : (fun i => 2 * i + 1) '' Set.Iio (M + 1) ⊆
      {n : ℕ | Odd n} ∩ Set.Iio (2 * (M + 1)) := by
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i < M + 1 := hi
    exact ⟨⟨i, rfl⟩, show 2 * i + 1 < 2 * (M + 1) by omega⟩
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio _).inter_of_right _)
  rw [Set.ncard_image_of_injective _ fun a b hab => by simpa using hab,
    Set.ncard_Iio_nat] at hcard
  omega

/-- For the odd numbers the two infinite summands are necessarily disjoint. -/
example : ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ Disjoint B C ∧
    ∀ b ∈ B, ∀ c ∈ C, Odd (b + c) := by
  obtain ⟨B, C, hB, hC, h⟩ := sumsetInPositiveUpperDensity_holds _ odd_upperDensity_pos
  have hodd : ∀ b ∈ B, ∀ c ∈ C, Odd (b + c) := fun b hb c hc => h (Set.add_mem_add hb hc)
  refine ⟨B, C, hB, hC, Set.disjoint_left.2 fun n hnB hnC => ?_, hodd⟩
  have hn := hodd n hnB n hnC
  rw [← two_mul] at hn
  exact (Nat.not_odd_iff_even.2 (even_two_mul n)) hn

/-- The union of the blocks from `4 ^ k` up to `2 * 4 ^ k`. -/
private def blocks : Set ℕ := {n | ∃ k, 4 ^ k ≤ n ∧ n < 2 * 4 ^ k}

private lemma blocks_upperDensity_pos : 0 < blocks.upperDensity := by
  refine upperDensity_pos fun M => ⟨2 * 4 ^ M, ?_, by positivity, ?_⟩
  · have : M < 4 ^ M := Nat.lt_pow_self (by norm_num)
    omega
  · have hsub : Set.Ico (4 ^ M) (2 * 4 ^ M) ⊆ blocks ∩ Set.Iio (2 * 4 ^ M) :=
      fun n hn => ⟨⟨M, hn.1, hn.2⟩, hn.2⟩
    have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio _).inter_of_right _)
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico] at hcard
    omega

/-- The blocks have gaps of unbounded length, yet they contain a sumset of two infinite sets. -/
example : (∀ k, ∀ n ∈ Set.Ico (2 * 4 ^ k) (4 ^ (k + 1)), n ∉ blocks) ∧
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ blocks := by
  refine ⟨?_, sumsetInPositiveUpperDensity_holds _ blocks_upperDensity_pos⟩
  rintro k n ⟨h1, h2⟩ ⟨l, h3, h4⟩
  rcases le_or_gt l k with hl | hl
  · have : 4 ^ l ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hl
    omega
  · have : 4 ^ (k + 1) ≤ 4 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    omega

/-- The powers of two do not contain a sumset of two infinite sets. -/
private lemma powers_no_sumset {B C : Set ℕ} (hB : B.Infinite) (hC : C.Infinite) :
    ¬ B + C ⊆ Set.range fun n : ℕ => 2 ^ n := by
  intro h
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨b', hb', hbb⟩ := hB.exists_gt b
  obtain ⟨c, hc, hcb⟩ := hC.exists_gt b'
  obtain ⟨i, hi⟩ := h (Set.add_mem_add hb hc)
  obtain ⟨j, hj⟩ := h (Set.add_mem_add hb' hc)
  simp only at hi hj
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
  rw [pow_succ] at this
  omega

/-- Positivity of the density is needed: the powers of two are infinite, contain no sumset of two
infinite sets, and hence do not have positive upper density. -/
example : (Set.range fun n : ℕ => 2 ^ n).Infinite ∧
    ¬ 0 < (Set.range fun n : ℕ => 2 ^ n).upperDensity := by
  refine ⟨Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl), fun h => ?_⟩
  obtain ⟨B, C, hB, hC, hBC⟩ := sumsetInPositiveUpperDensity_holds _ h
  exact powers_no_sumset hB hC hBC

end MathlibExtTest.Combinatorics.SumsetInPositiveDensityErdosProblem109
