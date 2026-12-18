/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tests for lacunary reciprocal sums

The existence theorem supplies two distinct positive rational sums of nonempty finite sets of
terms of the same strictly increasing lacunary sequence.

Sources:
* T. F. Bloom, Erdős Problems, Problem #355, https://www.erdosproblems.com/355.
* W. van Doorn and V. Kovač, Lacunary sequences whose reciprocal sums represent all rationals in
  an interval, arXiv:2509.24971 (2025), https://arxiv.org/abs/2509.24971; published in
  Acta Arithmetica (2026), https://doi.org/10.4064/aa251001-13-1.
-/

namespace MathlibExtTest.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355

open MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355Wanted

example : ∃ a : ℕ → ℕ, IsLacunary a ∧ StrictMono a ∧ ∃ q₁ q₂ : ℚ, 0 < q₁ ∧ q₁ < q₂ ∧
    ∃ S₁ S₂ : Finset ℕ, S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ≠ S₂ ∧
      (∀ m ∈ S₁, m ∈ Set.range a) ∧ (∀ m ∈ S₂, m ∈ Set.range a) ∧
      ∑ m ∈ S₁, (1 : ℚ) / m = q₁ ∧ ∑ m ∈ S₂, (1 : ℚ) / m = q₂ := by
  obtain ⟨a, ha, u, v, huv, hrep⟩ := lacunaryReciprocalSumsContainRationalInterval_holds
  have hmono : StrictMono a := by
    obtain ⟨c, hc, hg⟩ := ha.2
    apply strictMono_nat_of_lt_succ
    intro i
    have h : (a i : ℝ) < a (i + 1) :=
      lt_of_lt_of_le (by simpa only [one_mul] using
        mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr (ha.1 i))) (hg i)
    exact_mod_cast h
  obtain ⟨q₀, hq₀u, hq₀v⟩ := exists_rat_btwn huv
  obtain ⟨q₁, hq₁₀, hq₁v⟩ := exists_rat_btwn hq₀v
  obtain ⟨q₂, hq₂₁, hq₂v⟩ := exists_rat_btwn hq₁v
  obtain ⟨S₀, _, hS₀⟩ := hrep q₀ hq₀u hq₀v
  obtain ⟨S₁, hmem₁, hS₁⟩ := hrep q₁ (hq₀u.trans hq₁₀) hq₁v
  obtain ⟨S₂, hmem₂, hS₂⟩ := hrep q₂ (hq₀u.trans (hq₁₀.trans hq₂₁)) hq₂v
  have hq₀ : 0 ≤ q₀ := by
    rw [← hS₀]
    exact Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hq₁ : 0 < q₁ := hq₀.trans_lt (Rat.cast_lt.mp hq₁₀)
  have hq₂ : q₁ < q₂ := Rat.cast_lt.mp hq₂₁
  refine ⟨a, ha, hmono, q₁, q₂, hq₁, hq₂, S₁, S₂, ?_, ?_, ?_, hmem₁, hmem₂, hS₁, hS₂⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    rw [h] at hS₁
    simp only [Finset.sum_empty] at hS₁
    linarith
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    rw [h] at hS₂
    simp only [Finset.sum_empty] at hS₂
    linarith
  · intro h
    rw [h, hS₂] at hS₁
    linarith

end MathlibExtTest.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355
