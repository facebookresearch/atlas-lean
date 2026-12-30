/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A large triple intersection among six weighted supports

A point in `j` of the six supports contributes to `j.choose 3` triple intersections.
Since `j ≤ 2 + j.choose 3`, the excess above two full copies of the ambient mass is
bounded by the sum over the twenty triples.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem mass_double_count {ι : Type*} (T : Finset ι) (Q : Finset ℕ)
    (S : ι → Finset ℕ) (hS : ∀ i ∈ T, S i ⊆ Q) :
    (∑ i ∈ T, ∑ p ∈ S i, (p : ℝ)⁻¹) = ∑ p ∈ Q, ((T.filter (p ∈ S ·)).card : ℝ) * (p : ℝ)⁻¹ := by
  classical
  calc
    _ = ∑ i ∈ T, ∑ p ∈ Q with p ∈ S i, (p : ℝ)⁻¹ := by
      exact sum_congr rfl fun i hi ↦ by rw [filter_mem_eq_inter, inter_eq_right.mpr (hS i hi)]
    _ = ∑ p ∈ Q, ∑ i ∈ T with p ∈ S i, (p : ℝ)⁻¹ := by simp_rw [sum_filter]; rw [sum_comm]
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

/-- Given six subsets of a finite ambient set, there is a triple for which twenty times the
reciprocal mass of the common intersection is at least the sum of the six masses minus twice
the ambient mass. -/
public theorem exists_large_triple_intersection (Q : Finset ℕ) (S : Fin 6 → Finset ℕ)
    (hS : ∀ i, S i ⊆ Q) : ∃ t : Finset (Fin 6), t.card = 3 ∧
      (∑ i, ∑ p ∈ S i, (p : ℝ)⁻¹) - 2 * (∑ p ∈ Q, (p : ℝ)⁻¹) ≤
        20 * ∑ p ∈ Q.filter (fun p ↦ ∀ i ∈ t, p ∈ S i), (p : ℝ)⁻¹ := by
  classical
  let T := (univ : Finset (Fin 6)).powersetCard 3
  let R (t : Finset (Fin 6)) := Q.filter fun p ↦ ∀ i ∈ t, p ∈ S i
  let I (p : ℕ) := (univ : Finset (Fin 6)).filter (p ∈ S ·)
  have hcount (p : ℕ) (hp : p ∈ Q) : T.filter (p ∈ R ·) = (I p).powersetCard 3 := by
    ext t
    simp only [T, R, I, mem_filter, mem_powersetCard, subset_univ, true_and, hp]
    constructor
    · rintro ⟨hc, hs⟩
      exact ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _, hs i hi⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hc, fun i hi ↦ (mem_filter.mp (hs hi)).2⟩
  have hsum : (∑ i, ∑ p ∈ S i, (p : ℝ)⁻¹) ≤
      2 * (∑ p ∈ Q, (p : ℝ)⁻¹) + ∑ t ∈ T, ∑ p ∈ R t, (p : ℝ)⁻¹ := by
    rw [mass_double_count univ Q S (fun i _ ↦ hS i), mass_double_count T Q R
      (fun _ _ ↦ filter_subset ..), mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    rw [hcount p hp, card_powersetCard, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h6 : (I p).card ≤ 6 := (card_filter_le ..).trans (by decide)
    have hn (j : ℕ) (hj : j ≤ 6) : j ≤ 2 + j.choose 3 := by interval_cases j <;> decide
    exact_mod_cast hn _ h6
  have hc : T.card = 20 := by decide +kernel
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun t ↦ ∑ p ∈ R t, (p : ℝ)⁻¹)
    (card_pos.mp (by omega))
  refine ⟨t, (mem_powersetCard.mp ht).2, ?_⟩
  have hm := T.sum_le_card_nsmul _ _ hmax
  rw [nsmul_eq_mul, hc] at hm
  change _ ≤ 20 * ∑ p ∈ R t, (p : ℝ)⁻¹
  norm_num only [Nat.cast_ofNat] at hm
  linarith

end MathlibExt.NumberTheory.CrootUnitFractions
