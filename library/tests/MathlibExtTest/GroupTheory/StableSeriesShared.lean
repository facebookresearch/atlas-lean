/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.StableSeriesShared
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open MathlibExt.GroupTheory.StableSeriesShared

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

-- The identity automorphism stabilizes the two-step chain `0 ≤ V`.
example : HasStableSeries ({LinearEquiv.refl K V} : Set (V ≃ₗ[K] V)) := by
  refine ⟨1, (![⊥, ⊤] : Fin 2 → Submodule K V), rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    exact bot_le
  · intro i g hg w _
    rw [Set.mem_singleton_iff] at hg
    subst hg
    simp

-- The empty set of automorphisms is stable.
example : HasStableSeries (∅ : Set (V ≃ₗ[K] V)) := by
  refine ⟨1, (![⊥, ⊤] : Fin 2 → Submodule K V), rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    exact bot_le
  · intro i g hg
    simp at hg
