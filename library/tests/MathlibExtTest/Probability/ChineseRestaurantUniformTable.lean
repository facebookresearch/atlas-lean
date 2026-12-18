/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChineseRestaurantUniformTable
import Mathlib.Tactic.NormNum

/-!
# Tests for the size of a uniformly chosen table

The empty restaurant; the values `e_0 = 1` and `e_1 = 1 / 2` of `E[1 / (K_k + 1)]`, computed from
the process directly, and `e_2 = 5 / 12`, read off the normalisation; the full law for two and
three customers (`1/2, 1/2` and `5/12, 1/4, 1/3`, which a direct count over the five partitions
of three customers confirms); and the sizes that cannot occur.
-/

@[expose] public section

open Finset

namespace MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurant

open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-- With no customers there is no table: the law is the point mass at `0`. -/
example (θ : ℝ) (hθ : 0 < θ) : uniformTableSize θ hθ 0 = PMF.pure 0 := by
  have hπ : ∀ π : Finpartition (univ : Finset (Fin 0)), ¬ π.parts.Nonempty := fun π h ↦ by
    obtain ⟨B, hB⟩ := h
    obtain ⟨x, -⟩ := π.nonempty_of_mem_parts hB
    exact x.elim0
  simp [uniformTableSize, hπ]

private lemma sum_crp_toReal (n : ℕ) :
    ∑ π : Finpartition (univ : Finset (Fin n)), (crp 1 one_pos n π).toReal = 1 := by
  have h := (crp 1 one_pos n).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, h, ENNReal.toReal_one]

/-- `e_0 = 1`, directly: with no customers there is no table. -/
private lemma meanInvTablesAddOne_zero : meanInvTablesAddOne 0 = 1 := by
  have h0 : ∀ π : Finpartition (univ : Finset (Fin 0)), #π.parts = 0 := fun π ↦
    card_eq_zero.2 (Finpartition.parts_eq_empty_iff.2 (by simp))
  simp_rw [meanInvTablesAddOne, h0, Nat.cast_zero, zero_add, div_one]
  exact sum_crp_toReal 0

/-- `e_1 = 1 / 2`, directly: one customer sits at one table. -/
private lemma meanInvTablesAddOne_one : meanInvTablesAddOne 1 = 1 / 2 := by
  have h1 : ∀ π : Finpartition (univ : Finset (Fin 1)), #π.parts = 1 := fun π ↦ by
    have hle := π.card_parts_le_card
    have hpos := (π.parts_nonempty (by simp)).card_pos
    simp only [card_univ, Fintype.card_fin] at hle
    omega
  simp_rw [meanInvTablesAddOne, h1, ← sum_div, sum_crp_toReal]
  norm_num

/-- `e_2 = 5 / 12`, from the normalisation `e_2 / 1 + e_1 / 2 + e_0 / 3 = 1`. -/
private lemma meanInvTablesAddOne_two : meanInvTablesAddOne 2 = 5 / 12 := by
  have h := sum_meanInvTablesAddOne_div (n := 3) (by norm_num)
  rw [show Icc 1 3 = {1, 2, 3} by rfl, sum_insert (by decide), sum_pair (by norm_num)] at h
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one] at h
  linarith

/-- One customer: the only table has one customer. -/
example : (uniformTableSize 1 one_pos 1 1).toReal = 1 := by
  rw [uniformTableSize_one_apply le_rfl le_rfl]
  simp [meanInvTablesAddOne_zero]

/-- Two customers: a uniformly chosen table has one or two customers, each with
probability `1 / 2`. -/
example : (uniformTableSize 1 one_pos 2 1).toReal = 1 / 2 ∧
    (uniformTableSize 1 one_pos 2 2).toReal = 1 / 2 := by
  rw [uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one]

/-- Three customers: sizes `1, 2, 3` with probabilities `5/12, 1/4, 1/3`. -/
example : (uniformTableSize 1 one_pos 3 1).toReal = 5 / 12 ∧
    (uniformTableSize 1 one_pos 3 2).toReal = 1 / 4 ∧
    (uniformTableSize 1 one_pos 3 3).toReal = 1 / 3 := by
  rw [uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one, meanInvTablesAddOne_two]

/-- No table is empty, and none has more customers than the restaurant. -/
example : uniformTableSize 1 one_pos 3 0 = 0 ∧ uniformTableSize 1 one_pos 3 4 = 0 :=
  ⟨uniformTableSize_one_apply_eq_zero (by norm_num) (Or.inl rfl),
    uniformTableSize_one_apply_eq_zero (by norm_num) (Or.inr (by norm_num))⟩

end MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurant
