/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.LowerMassCover
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.NormNum

/-! # Compact supports, saturation and the open-ball boundary -/

open MeasureTheory Metric

-- Recover actual centers in the compact support under the original assumptions.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (_hcompact : IsCompact P.support)
    {a b r : ℝ} (ha : 0 < a) (_hb : 0 < b) (hr : 0 < r)
    (hlower : ∀ x ∈ P.support, ∀ t : ℝ, 0 < t → min 1 (a * t ^ b) ≤ P.real (ball x t)) :
    ∃ C : Finset X, (↑C : Set X) ⊆ P.support ∧
      (∀ x ∈ P.support, ∃ y ∈ C, x ∈ ball y r) ∧
      (C.card : ℝ) ≤ max 1 ((2 : ℝ) ^ b / (a * r ^ b)) := by
  obtain ⟨k, least, hk⟩ := isLeast_card_openBall_cover_of_lower_mass P P.support ha hr hlower
  obtain ⟨C, hcard, hsub, cover⟩ := least.1
  exact ⟨C, hsub, cover, by rwa [hcard]⟩

-- For a unit atom the least size is one even though the bare ratio is only one half.
example : IsLeast {k : ℕ | ∃ C : Finset ℝ, C.card = k ∧ (↑C : Set ℝ) ⊆ {0} ∧
    ∀ x ∈ ({0} : Set ℝ), ∃ y ∈ C, x ∈ ball y 4} 1 ∧
    (2 : ℝ) ^ (1 : ℝ) / (1 * (4 : ℝ) ^ (1 : ℝ)) < 1 := by
  let P := Measure.dirac (0 : ℝ)
  have hlower : ∀ x ∈ ({0} : Set ℝ), ∀ t : ℝ, 0 < t →
      min 1 (1 * t ^ (1 : ℝ)) ≤ P.real (ball x t) := by
    intro x hx t ht
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [measureReal_def, Measure.dirac_apply_of_mem (mem_ball_self ht), ENNReal.toReal_one]
    exact min_le_left _ _
  obtain ⟨k, least, hk⟩ := isLeast_card_openBall_cover_of_lower_mass P {0}
    (a := 1) (b := 1) (r := 4) zero_lt_one (by norm_num) hlower
  have hpos : 1 ≤ k := by
    obtain ⟨C, hcard, _, cover⟩ := least.1
    obtain ⟨y, hy, _⟩ := cover 0 (by simp)
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨y, hy⟩
  have hle : (k : ℝ) ≤ 1 := hk.trans (by norm_num [Real.rpow_one, max_le_iff])
  rw [le_antisymm (Nat.cast_le_one.mp hle) hpos] at least
  exact ⟨least, by norm_num [Real.rpow_one]⟩

-- At distance exactly one a single closed ball works. Two internal open balls are necessary.
example : (∀ C : Finset ℝ, (↑C : Set ℝ) ⊆ {0, 1} →
    (∀ x ∈ ({0, 1} : Set ℝ), ∃ y ∈ C, x ∈ ball y 1) → 2 ≤ C.card) ∧
    ∀ x ∈ ({0, 1} : Set ℝ), x ∈ closedBall (0 : ℝ) 1 := by
  constructor
  · intro C hsub cover
    obtain ⟨u, hu, hu0⟩ := cover 0 (by simp)
    obtain ⟨v, hv, hv1⟩ := cover 1 (by simp)
    refine Finset.one_lt_card.mpr ⟨u, hu, v, hv, ?_⟩
    intro huv
    subst v
    rcases Set.mem_insert_iff.mp (hsub hu) with h | h
    · rw [h, mem_ball, Real.dist_eq] at hv1
      norm_num at hv1
    · rw [Set.mem_singleton_iff.mp h, mem_ball, Real.dist_eq] at hu0
      norm_num at hu0
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h, mem_closedBall, dist_self]
      exact zero_le_one
    · rw [Set.mem_singleton_iff.mp h, mem_closedBall, Real.dist_eq]
      norm_num
