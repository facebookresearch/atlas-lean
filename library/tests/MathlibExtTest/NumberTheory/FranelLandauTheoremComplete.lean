/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FranelLandauTheoremComplete
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Asymptotics
open scoped Rat

namespace MetaMathlibExtTest

/-- Positive test (forward direction): under the Riemann hypothesis, `franel_landau` yields the
mean-square Farey discrepancy bound `∑ δ_{N,k}^2 = O(N^{-1 + 1/10})`. -/
example (hRH : RiemannHypothesis) :
    (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
        ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
      =O[Filter.atTop]
    (fun N : ℕ => (N : ℝ) ^ (-1 + (1 / 10 : ℝ))) :=
  MetaMathlibExt.franel_landau.mp hRH (1 / 10) (by norm_num)

/-- Positive test (reverse direction): the `O(N^{-1 + ε})` Farey discrepancy bound implies the
Riemann hypothesis via `franel_landau`. -/
example
    (h : ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) ^ (-1 + ε))) :
    RiemannHypothesis :=
  MetaMathlibExt.franel_landau.mpr h

/-- Concrete nonzero evaluation at `N = 3`: the Farey sequence of order 3 is
`[0, 1/3, 1/2, 2/3, 1]` and its mean-square discrepancy sum equals `1 / 72 ≠ 0`. -/
example :
    ∑ k : Fin (Farey.fareySeq 3).length,
      ((((Farey.fareySeq 3).get k : ℚ) : ℝ) -
        ((k : ℕ) : ℝ) / (((Farey.fareySeq 3).length - 1 : ℕ) : ℝ)) ^ 2 = 1 / 72 := by
  have hfin : Farey.fareyFinset 3 = ({0, 1 / 3, 1 / 2, 2 / 3, 1} : Finset ℚ) := by
    ext q
    simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨d, ⟨hd1, hd3⟩, a, ⟨_, had⟩, rfl⟩
      rw [Rat.divInt_eq_div]
      interval_cases d <;> interval_cases a <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, by omega, 0, by omega, by rw [Rat.divInt_eq_div]; norm_num⟩
      · exact ⟨3, by omega, 1, by omega, by rw [Rat.divInt_eq_div]; norm_num⟩
      · exact ⟨2, by omega, 1, by omega, by rw [Rat.divInt_eq_div]; norm_num⟩
      · exact ⟨3, by omega, 2, by omega, by rw [Rat.divInt_eq_div]; norm_num⟩
      · exact ⟨1, by omega, 1, by omega, by rw [Rat.divInt_eq_div]; norm_num⟩
  have hseq : Farey.fareySeq 3 = [0, 1 / 3, 1 / 2, 2 / 3, 1] := by
    have hsorted1 : (Farey.fareySeq 3).Pairwise (· ≤ ·) :=
      (Farey.fareyFinset 3).pairwise_sort (· ≤ ·)
    have hsorted2 : ([0, 1 / 3, 1 / 2, 2 / 3, 1] : List ℚ).Pairwise (· ≤ ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      norm_num
    have hnd1 : (Farey.fareySeq 3).Nodup := (Farey.fareyFinset 3).sort_nodup (· ≤ ·)
    have hnd2 : ([0, 1 / 3, 1 / 2, 2 / 3, 1] : List ℚ).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      norm_num
    have hperm : (Farey.fareySeq 3).Perm [0, 1 / 3, 1 / 2, 2 / 3, 1] := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro q
      simp [Farey.fareySeq, hfin]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2
  rw [hseq]
  simp [Fin.sum_univ_five]
  norm_num

/-- Genuine negative boundary test: unconditionally, the mean-square Farey discrepancy is NOT
`O(N^{-3})`, because for every `N ≥ 4` the second Farey term `F_N(1) = 1 / N` satisfies
`δ_{N,1} = 1 / N - 1 / (L_N - 1) ≥ 1 / (3 N)`, forcing `∑ δ_{N,k}^2 ≥ 1 / (9 N^2)`. -/
example :
    ¬ ((fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) ^ (-3 : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  -- Choose `N` large enough that `N ≥ max N₀ 4` and `9 * |C| < N`
  set N : ℕ := max (max N₀ 4) (Nat.ceil (9 * |C|) + 1)
  have hN_ge : N₀ ≤ N := (le_max_left N₀ 4).trans (le_max_left _ _)
  have hN4 : 4 ≤ N := (le_max_right N₀ 4).trans (le_max_left _ _)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_gt_C : 9 * |C| < (N : ℝ) := by
    have h1 : Nat.ceil (9 * |C|) + 1 ≤ N := le_max_right _ _
    have h2 : 9 * |C| ≤ (Nat.ceil (9 * |C|) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (9 * |C|) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  -- Lower bound `(fareyFinset N).card ≥ 2 * N - 1` via two disjoint families in `(0, 1]`
  set S₁ : Finset ℚ := (Finset.Icc 1 N).image (fun k : ℕ => ((k : ℤ) /. (N : ℕ)))
  set S₂ : Finset ℚ := (Finset.Icc 1 (N - 2)).image (fun k : ℕ => ((k : ℤ) /. (N - 1 : ℕ)))
  have hS₁_sub : S₁ ⊆ (Farey.fareyFinset N).erase 0 := by
    intro q hq
    simp only [S₁, Finset.mem_image, Finset.mem_Icc] at hq
    obtain ⟨k, ⟨hk1, hkN⟩, rfl⟩ := hq
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rw [Rat.divInt_eq_div]
      exact div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
        (by exact_mod_cast (by omega : N ≠ 0))
    · simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      exact ⟨N, ⟨by omega, le_rfl⟩, k, ⟨by omega, hkN⟩, rfl⟩
  have hS₂_sub : S₂ ⊆ (Farey.fareyFinset N).erase 0 := by
    intro q hq
    simp only [S₂, Finset.mem_image, Finset.mem_Icc] at hq
    obtain ⟨k, ⟨hk1, hkN⟩, rfl⟩ := hq
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rw [Rat.divInt_eq_div]
      exact div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
        (by exact_mod_cast (by omega : N - 1 ≠ 0))
    · simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      exact ⟨N - 1, ⟨by omega, by omega⟩, k, ⟨by omega, by omega⟩, rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨a, ⟨_, _⟩, rfl⟩ := h1
    obtain ⟨b, ⟨hb1, hbN⟩, heq⟩ := h2
    rw [Rat.divInt_eq_div, Rat.divInt_eq_div] at heq
    push_cast at heq
    have hmul : (b : ℚ) * (N : ℚ) = (a : ℚ) * ((N - 1 : ℕ) : ℚ) := by
      have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hN10 : ((N - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
      field_simp [hN0, hN10] at heq
      linarith
    have hmulN : b * N = a * (N - 1) := by exact_mod_cast hmul
    have hdvd : (N - 1) ∣ b * N := ⟨a, by linarith⟩
    have hcop : Nat.Coprime (N - 1) N := by
      have hsub : N = (N - 1) + 1 := by omega
      rw [hsub]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hdvd_b : (N - 1) ∣ b := hcop.dvd_of_dvd_mul_right hdvd
    have hle : N - 1 ≤ b := Nat.le_of_dvd (by omega) hdvd_b
    omega
  have hcard1 : S₁.card = N := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      dsimp only at h
      rw [Rat.divInt_eq_div, Rat.divInt_eq_div] at h
      have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have : (a : ℚ) = (b : ℚ) := by field_simp [hN0] at h; exact h
      exact_mod_cast this
  have hcard2 : S₂.card = N - 2 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      dsimp only at h
      rw [Rat.divInt_eq_div, Rat.divInt_eq_div] at h
      push_cast at h
      have hN10 : ((N - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
      have : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hN10).mp h
      exact_mod_cast this
  have hzero_mem : (0 : ℚ) ∈ Farey.fareyFinset N := by
    simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    exact ⟨1, ⟨le_rfl, by omega⟩, 0, ⟨le_rfl, by omega⟩, by simp⟩
  have hlen_eq : (Farey.fareySeq N).length = (Farey.fareyFinset N).card := by
    simp [Farey.fareySeq, Finset.length_sort]
  have hlen_ge : 2 * N - 2 ≤ (Farey.fareySeq N).length - 1 := by
    have h1 : (S₁ ∪ S₂).card ≤ ((Farey.fareyFinset N).erase 0).card :=
      Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Finset.card_erase_of_mem hzero_mem]
      at h1
    omega
  -- Identify `F_N(1) ≥ 1 / N` (in fact `F_N(1) = 1 / N`)
  have hlen_gt1 : 1 < (Farey.fareySeq N).length := by omega
  let k₁ : Fin (Farey.fareySeq N).length := ⟨1, hlen_gt1⟩
  have hF1_ge : (1 : ℝ) / (N : ℝ) ≤ (((Farey.fareySeq N).get k₁ : ℚ) : ℝ) := by
    have hmono : StrictMono (Farey.fareySeq N).get := by
      have hle : (Farey.fareySeq N).Pairwise (· ≤ ·) :=
        (Farey.fareyFinset N).pairwise_sort (· ≤ ·)
      have hnd : (Farey.fareySeq N).Nodup := (Farey.fareyFinset N).sort_nodup (· ≤ ·)
      intro i j hij
      exact lt_of_le_of_ne (List.pairwise_iff_get.mp hle i j hij)
        (fun heq => absurd (List.Nodup.get_inj_iff hnd |>.mp heq) (ne_of_lt hij))
    have hF1_pos : (0 : ℚ) < (Farey.fareySeq N).get k₁ := by
      have h0_nonneg : (0 : ℚ) ≤ (Farey.fareySeq N).get ⟨0, by omega⟩ := by
        have hmem : (Farey.fareySeq N).get ⟨0, by omega⟩ ∈ Farey.fareyFinset N :=
          (Farey.fareyFinset N).mem_sort (· ≤ ·) |>.mp (List.get_mem _ _)
        simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
        obtain ⟨d, ⟨hd1, _⟩, a, ⟨_, _⟩, hq⟩ := hmem
        rw [← hq, Rat.divInt_eq_div]
        positivity
      exact lt_of_le_of_lt h0_nonneg (hmono (Fin.mk_lt_mk.mpr (by norm_num)))
    have hF1_mem : (Farey.fareySeq N).get k₁ ∈ Farey.fareyFinset N :=
      (Farey.fareyFinset N).mem_sort (· ≤ ·) |>.mp (List.get_mem _ _)
    simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hF1_mem
    obtain ⟨d, ⟨hd1, hdN⟩, a, ⟨_, _⟩, hq⟩ := hF1_mem
    have ha_pos : 1 ≤ a := by
      by_contra h
      push Not at h
      have ha0 : a = 0 := by omega
      rw [ha0, Nat.cast_zero, Rat.zero_divInt] at hq
      rw [← hq] at hF1_pos
      exact lt_irrefl 0 hF1_pos
    have hq_ge : (1 : ℚ) / (N : ℚ) ≤ (Farey.fareySeq N).get k₁ := by
      rw [← hq, Rat.divInt_eq_div]
      have hd_pos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
      have ha1Q : (1 : ℚ) ≤ a := by exact_mod_cast ha_pos
      have hdNQ : (d : ℚ) ≤ N := by exact_mod_cast hdN
      calc (1 : ℚ) / (N : ℚ) ≤ (1 : ℚ) / (d : ℚ) := one_div_le_one_div_of_le hd_pos hdNQ
        _ ≤ (a : ℚ) / (d : ℚ) := div_le_div_of_nonneg_right ha1Q hd_pos.le
    have hq_geR : (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) ≤ (((Farey.fareySeq N).get k₁ : ℚ) : ℝ) := by
      exact_mod_cast hq_ge
    simpa using hq_geR
  -- Deduce `δ_{N,1} ≥ 1 / (3 N)` and `∑ δ_{N,k}^2 ≥ 1 / (9 N^2)`
  have hL_ge : (3 : ℝ) / 2 * (N : ℝ) ≤ (((Farey.fareySeq N).length - 1 : ℕ) : ℝ) := by
    have h1 : (2 * N - 2 : ℝ) ≤ (((Farey.fareySeq N).length - 1 : ℕ) : ℝ) := by
      have : 2 * N - 2 ≤ (Farey.fareySeq N).length - 1 := hlen_ge
      have h2 : ((2 * N - 2 : ℕ) : ℝ) ≤ (((Farey.fareySeq N).length - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)] at h2
      push_cast at h2; exact h2
    have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    linarith
  have hδ1_ge : (1 : ℝ) / (3 * (N : ℝ)) ≤
      (((Farey.fareySeq N).get k₁ : ℚ) : ℝ) -
        ((k₁ : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ) := by
    have hinv_le : (1 : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ) ≤
        (2 : ℝ) / (3 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have hk1_val : ((k₁ : ℕ) : ℝ) = 1 := by simp [k₁]
    rw [hk1_val]
    have hsplit : (1 : ℝ) / (N : ℝ) - 2 / (3 * (N : ℝ)) = 1 / (3 * (N : ℝ)) := by
      field_simp [hN_pos.ne']; ring
    linarith
  have hsum_ge : (1 : ℝ) / (9 * (N : ℝ) ^ 2) ≤
      ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2 := by
    have hterm_le :
        ((((Farey.fareySeq N).get k₁ : ℚ) : ℝ) -
          ((k₁ : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2 ≤
        ∑ k : Fin (Farey.fareySeq N).length,
          ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
            ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2 :=
      Finset.single_le_sum
        (f := fun k : Fin (Farey.fareySeq N).length =>
          ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
            ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k₁)
    have hsq_ge : (1 : ℝ) / (9 * (N : ℝ) ^ 2) ≤
        ((((Farey.fareySeq N).get k₁ : ℚ) : ℝ) -
          ((k₁ : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2 := by
      have h1 : ((1 : ℝ) / (3 * (N : ℝ))) ^ 2 = 1 / (9 * (N : ℝ) ^ 2) := by ring
      rw [← h1]
      exact pow_le_pow_left₀ (by positivity) hδ1_ge 2
    exact hsq_ge.trans hterm_le
  -- Contradict `O(N^{-3})` at `N`
  have hbound := hN₀ N hN_ge
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hbound
  have hrpow : (N : ℝ) ^ (-3 : ℝ) = 1 / (N : ℝ) ^ 3 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat,
      one_div]
  rw [hrpow] at hbound
  have hle_abs : C * (1 / (N : ℝ) ^ 3) ≤ |C| / (N : ℝ) ^ 3 := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hcontra : (1 : ℝ) / (9 * (N : ℝ) ^ 2) ≤ |C| / (N : ℝ) ^ 3 :=
    (hsum_ge.trans hbound).trans hle_abs
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  nlinarith

end MetaMathlibExtTest
