/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SamplingTail
public import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous preservation of large disagreement sets

Sampling a prescribed number of vertices misses the required fraction of any one test set
with exponentially small probability. A union bound covers a finite family of test sets.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem capture_one {V : Type*} [DecidableEq V] (U D : Finset V) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ U.card) (hD : D ⊆ U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : δ * U.card ≤ D.card) :
    (((U.powersetCard m).filter fun x => ((x ∩ D).card : ℝ) < δ * m / 2).card : ℝ) ≤
      (U.powersetCard m).card * Real.exp (-(δ ^ 2 * m) / 16) := by
  let w (i : V) : ℝ := if i ∈ D then 0 else 1
  have hw (x : Finset V) : ∑ i ∈ x, w i = ((x \ D).card : ℝ) := by
    rw [← filter_notMem_eq_sdiff, ← sum_boole]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ D <;> simp [w, h]
  have hn : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmn)
  have ht : 0 ≤ δ * m / 2 := by positivity
  have h := sample_upper_tail U w hm hmn (b := 1) zero_lt_one ht
    (fun i _ => by by_cases hi : i ∈ D <;> simp [w, hi])
  dsimp only at h
  have hexp : -(δ * m / 2) ^ 2 / (4 * m * (1 : ℝ)^2) = -(δ ^ 2 * m) / 16 := by
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    field_simp
    ring
  rw [hexp] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hxS, hxD⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxS, ?_⟩
  rw [hw, hw, card_sdiff_of_subset hD, Nat.cast_sub (card_le_card hD)]
  have hdiff := congrArg (Nat.cast : ℕ → ℝ) (card_inter_add_card_sdiff x D)
  rw [Nat.cast_add, (mem_powersetCard.mp hxS).2] at hdiff
  have hμ : (m : ℝ) / U.card * (U.card - (D.card : ℝ)) ≤ m - δ * m := by
    apply le_of_mul_le_mul_right (a := (U.card : ℝ)) _ hn
    rw [mul_right_comm, div_mul_cancel₀ _ hn.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α := ℝ) m)]
  linarith only [hxD, hdiff, hμ]

/-- If each test set in `F` occupies at least the fraction `δ ≥ 0` of `U`, the fraction of
`m`-subsets of `U` capturing fewer than `δ m / 2` points of at least one test set is at most
`F.card * exp (-δ² m / 16)`, for `0 < m ≤ U.card`. Both sides count samples. -/
public theorem simultaneous_capture {V : Type*} [DecidableEq V] (U : Finset V)
    (F : Finset (Finset V)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ U.card) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ D ∈ F, D ⊆ U ∧ δ * U.card ≤ D.card) :
    (((U.powersetCard m).filter fun x => ∃ D ∈ F, ((x ∩ D).card : ℝ) < δ * m / 2).card : ℝ) ≤
      F.card * ((U.powersetCard m).card * Real.exp (-(δ ^ 2 * m) / 16)) := by
  let bad D := (U.powersetCard m).filter fun x => ((x ∩ D).card : ℝ) < δ * m / 2
  have hsub : ((U.powersetCard m).filter fun x => ∃ D ∈ F, ((x ∩ D).card : ℝ) < δ * m / 2) ⊆
      F.biUnion bad := by
    intro x hx
    obtain ⟨hS, D, hD, h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨D, hD, mem_filter.mpr ⟨hS, h⟩⟩
  calc
    _ ≤ ∑ D ∈ F, ((bad D).card : ℝ) := by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _D ∈ F, ((U.powersetCard m).card : ℝ) * Real.exp (-(δ ^ 2 * m) / 16) :=
      sum_le_sum fun D hD => capture_one U D hm hmn (hF D hD).1 hδ (hF D hD).2
    _ = _ := by simp

/-- If the union-bound loss for `simultaneous_capture` is strictly below one half, more than
half of all `m`-subsets of `U` capture at least `δ m / 2` members of every test set. -/
public theorem capture_majority {V : Type*} [DecidableEq V] (U : Finset V) (F : Finset (Finset V))
    {m : ℕ} (hm : 0 < m) (hmn : m ≤ U.card) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ D ∈ F, D ⊆ U ∧ δ * U.card ≤ D.card)
    (hbound : F.card * Real.exp (-(δ ^ 2 * m) / 16) < 1 / 2) :
    (U.powersetCard m).card < 2 * ((U.powersetCard m).filter fun x =>
      ∀ D ∈ F, δ * m / 2 ≤ ((x ∩ D).card : ℝ)).card := by
  let S := U.powersetCard m
  let ok (x : Finset V) := ∀ D ∈ F, δ * m / 2 ≤ ((x ∩ D).card : ℝ)
  have he : S.filter (fun x => ¬ok x) = S.filter (fun x => ∃ D ∈ F,
      ((x ∩ D).card : ℝ) < δ * m / 2) := filter_congr fun _ _ => by simp [ok]
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (by
    dsimp only [S]; rw [card_powersetCard]; exact Nat.choose_pos hmn)
  have h := simultaneous_capture U F hm hmn hδ hF
  change ((S.filter _).card : ℝ) ≤ _ at h
  rw [← he] at h
  have hcnt := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := S) ok)
  rw [Nat.cast_add] at hcnt
  change S.card < 2 * (S.filter ok).card
  have hbad : 2 * ((S.filter fun x => ¬ok x).card : ℝ) < S.card := by
    nlinarith only [h, mul_lt_mul_of_pos_right hbound hs]
  exact_mod_cast (by linarith only [hcnt, hbad] : (S.card : ℝ) < 2 * (S.filter ok).card)

end MathlibExt.GraphTheory.RamseyInducedSizes
