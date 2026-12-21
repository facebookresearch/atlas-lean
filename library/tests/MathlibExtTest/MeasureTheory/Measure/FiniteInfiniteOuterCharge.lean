/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.FiniteInfiniteOuterCharge

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

-- A unit infinite-set charge is allowed. Empty, nonempty finite and infinite sets are tested.
example : let m := finiteInfiniteOuterCharge ℕ 1 le_rfl
    m ∅ = 0 ∧ m {0, 1} = 1 ∧ m univ = 1 := by
  classical
  have hn : ({0, 1} : Set ℕ).Nonempty := ⟨0, by simp⟩
  simp [finiteInfiniteOuterCharge, OuterMeasure.coe_mk, hn.ne_empty]

-- Neither point of the two-point space splits the charge, although both trivial sets do.
example (s : Set Bool) (hs : s = ∅ ∨ s = univ) :
    MeasurableSet[(finiteInfiniteOuterCharge Bool 3 (by norm_num)).caratheodory] s ∧
    ¬MeasurableSet[(finiteInfiniteOuterCharge Bool 3 (by norm_num)).caratheodory] {false} := by
  refine ⟨(finiteInfiniteOuterCharge_caratheodory_iff _ s).mpr hs, fun hm ↦ ?_⟩
  rcases (finiteInfiniteOuterCharge_caratheodory_iff _ _).mp hm with h | h
  · simp at h
  · have ht : true ∈ ({false} : Set Bool) := h ▸ mem_univ true
    simp at ht

-- Record the increasing and decreasing failures for the very same finite charge.
example : let m := finiteInfiniteOuterCharge ℕ 2 (by norm_num)
    m univ < ∞ ∧ ¬Tendsto (fun n : ℕ ↦ m (Iic n)) atTop (𝓝 (m univ)) ∧
      ¬Tendsto (fun n : ℕ ↦ m (Ici n)) atTop (𝓝 0) := by
  obtain ⟨hall, _, _, hlow, _, _, hhigh⟩ := finiteInfiniteOuterCharge_not_continuous_monotone
  exact ⟨hall ▸ (by norm_num : (2 : ℝ≥0∞) < ∞), hlow, by simpa using hhigh⟩

-- Changing the σ-algebra cannot repair the charge: this includes the indiscrete σ-algebra.
example (μ : @Measure ℕ ⊥) :
    finiteInfiniteOuterCharge ℕ 3 (by norm_num) ≠ @Measure.toOuterMeasure ℕ ⊥ μ :=
  finiteInfiniteOuterCharge_ne_toOuterMeasure (b := 3) (by norm_num) ⊥ μ
