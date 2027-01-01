/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ScreeningRemovedFraction

/-! Tests of the daily screening model: the first positive scheduled test is the least positive
scheduled day when there is one, and `⊤` when no scheduled test is positive or the positive
scheduled days are unbounded below; with neither a positive test nor self-isolation, nothing is
removed. -/

open Domains.Biology.Epidemiology.ScreeningRemovedFraction

namespace DomainsTest.Biology.Epidemiology.ScreeningRemovedFraction

variable (V : ℤ → ℝ) (L : ℝ) (D φ : ℕ)

-- No scheduled test is positive: the minimum of the empty set is `⊤`.
example (h : ∀ t, V t ≤ L) : firstPositiveTest V L D φ = ⊤ := by
  have hS : {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ (h t).not_gt ht.1
  rw [firstPositiveTest, hS, Set.image_empty, WithTop.sInf_empty]

-- A least positive scheduled day `t₀` is the first positive test.
example {t₀ : ℤ} (h : IsLeast {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]} t₀) :
    firstPositiveTest V L D φ = t₀ := by
  rw [firstPositiveTest, ← WithTop.coe_sInf' ⟨t₀, h.1⟩ ⟨t₀, h.2⟩, h.csInf_eq]

-- Positive scheduled days unbounded below have no least element; the value is then `⊤`.
example (h : ¬ BddBelow {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]}) :
    firstPositiveTest V L D φ = ⊤ := by
  have hS : ¬ BddBelow (((↑) : ℤ → WithTop ℤ) ''
      {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]}) := by
    rintro ⟨b, hb⟩
    induction b using WithTop.recTopCoe with
    | top =>
      obtain ⟨t, ht, -⟩ := not_bddBelow_iff.1 h 0
      exact not_le.2 (WithTop.coe_lt_top t) (hb ⟨t, ht, rfl⟩)
    | coe b => exact h ⟨b, fun t ht ↦ WithTop.coe_le_coe.1 (hb ⟨t, ht, rfl⟩)⟩
  rw [firstPositiveTest]
  exact ite_eq_left (Or.inr hS)

-- With no positive scheduled test and no self-isolation, the person never isolates and the
-- removed fraction is `0`.
example (F : ℤ → ℝ) (T : ℕ) (h : ∀ t, V t ≤ L) : removedFraction F V L D φ T ⊤ = 0 := by
  have hS : {t : ℤ | L < V t ∧ t ≡ (φ : ℤ) [ZMOD (D : ℤ)]} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ (h t).not_gt ht.1
  have hτ : firstPositiveTest V L D φ = ⊤ := by
    rw [firstPositiveTest, hS, Set.image_empty, WithTop.sInf_empty]
  simp [removedFraction, isolationDay, hτ]

end DomainsTest.Biology.Epidemiology.ScreeningRemovedFraction
