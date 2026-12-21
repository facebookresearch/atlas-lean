/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.SetTheory.Ultrafilter.Normal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Ordinal.Basic

open Filter Set

-- Specializing to the initial ordinal of a cardinal gives the regressive-function criterion.
example {κ : Cardinal} (U : Ultrafilter κ.ord.ToType) : U.IsNormal ↔
    ∀ h : κ.ord.ToType → κ.ord.ToType, (∀ᶠ i in U, h i < i) →
      ∃ γ, ∀ᶠ i in U, h i = γ := Iff.rfl

-- Normality alone does not imply nonprincipality.
example (a : ℕ) : (pure a : Ultrafilter ℕ).IsNormal := by simp

-- Predecessor decreases away from zero, but each fiber is finite. The first fact is only
-- eventual: demanding a globally regressive function would make this test vacuous.
example : ¬ (hyperfilter ℕ).IsNormal := by
  intro h
  have hreg : {n : ℕ | n.pred < n} ∈ hyperfilter ℕ := by
    apply Filter.mem_of_superset (compl_mem_hyperfilter_of_finite (finite_singleton 0))
    intro n hn
    exact Nat.pred_lt (by simpa using hn)
  obtain ⟨a, ha⟩ := h Nat.pred hreg
  apply notMem_hyperfilter_of_finite _ ha
  apply (finite_le_nat (a + 1)).subset
  intro n hn
  change n.pred = a at hn
  change n ≤ a + 1
  cases n <;> simp_all
