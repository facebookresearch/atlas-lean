/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Complement symmetry of half samples

A half sample and its complement have weight sums adding to the population total. This allows
one to keep a high-probability condition when choosing a half with a one-sided discrepancy.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- At least half of the `m`-subsets of a `2m`-element population have weight sum at most half
the population total. Weights may be signed. -/
public theorem half_below_mean {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hU : U.card = 2 * m) :
    (U.powersetCard m).card ≤
      2 * ((U.powersetCard m).filter fun x => 2 * ∑ v ∈ x, w v ≤ ∑ v ∈ U, w v).card := by
  classical
  let S := U.powersetCard m
  let small (x : Finset V) := 2 * ∑ v ∈ x, w v ≤ ∑ v ∈ U, w v
  have hle : (S.filter (fun x => ¬small x)).card ≤ (S.filter small).card := by
    apply card_le_card_of_injOn (U \ ·)
    · intro x hx
      obtain ⟨hs, h⟩ := mem_filter.mp hx
      obtain ⟨hxU, hxm⟩ := mem_powersetCard.mp hs
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hxU, hU, hxm]; omega
      · dsimp only [small] at h ⊢
        linarith only [sum_sdiff (f := w) hxU, lt_of_not_ge h]
    · intro x hx y hy he
      have hxU := (mem_powersetCard.mp (mem_filter.mp hx).1).1
      have hyU := (mem_powersetCard.mp (mem_filter.mp hy).1).1
      simpa only [Finset.sdiff_sdiff_eq_self hxU, Finset.sdiff_sdiff_eq_self hyU] using
        congrArg (U \ ·) he
  have hcnt := card_filter_add_card_filter_not (s := S) small
  change S.card ≤ 2 * (S.filter small).card
  omega

/-- If more than half of all half samples of `U` satisfy `P`, one such sample has weight sum
at most half the population sum. -/
public theorem exists_good_half_below_mean {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hU : U.card = 2 * m) (P : Finset V → Prop) [DecidablePred P]
    (hgood : (U.powersetCard m).card < 2 * ((U.powersetCard m).filter P).card) :
    ∃ x ∈ U.powersetCard m, P x ∧ 2 * ∑ v ∈ x, w v ≤ ∑ v ∈ U, w v := by
  let S := U.powersetCard m
  let low (x : Finset V) := 2 * ∑ v ∈ x, w v ≤ ∑ v ∈ U, w v
  have hl : S.card ≤ 2 * (S.filter low).card := half_below_mean U w hU
  have hcnt := card_filter_add_card_filter_not (s := S) P
  have hgt : (S.filter (fun x => ¬P x)).card < (S.filter low).card := by
    change S.card < 2 * (S.filter P).card at hgood
    omega
  obtain ⟨x, hxl, hxP⟩ := exists_mem_notMem_of_card_lt_card hgt
  obtain ⟨hx, hlow⟩ := mem_filter.mp hxl
  exact ⟨x, hx, by_contra (fun hp => hxP (mem_filter.mpr ⟨hx, hp⟩)), hlow⟩

/-- For a fixed score difference `d` and incremental weights of total `g` on `2m` vertices,
either the full score difference is at least `g/4`, or the reverse difference on a half sample
is at least `g/4`. The half sample can satisfy any property holding on more than half the
samples. -/
public theorem full_or_reversed_half {V : Type*} (U : Finset V) (w : V → ℝ) (d : ℝ) {m : ℕ}
    (hU : U.card = 2 * m) (P : Finset V → Prop) [DecidablePred P]
    (hgood : (U.powersetCard m).card < 2 * ((U.powersetCard m).filter P).card) :
    let g := ∑ v ∈ U, w v
    g / 4 ≤ d + g ∨ ∃ x ∈ U.powersetCard m, P x ∧ g / 4 ≤ -(d + ∑ v ∈ x, w v) := by
  dsimp only
  by_cases h : (∑ v ∈ U, w v) / 4 ≤ d + ∑ v ∈ U, w v
  · exact Or.inl h
  obtain ⟨x, hx, hp, hw⟩ := exists_good_half_below_mean U w hU P hgood
  exact Or.inr ⟨x, hx, hp, by linarith only [hw, lt_of_not_ge h]⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
