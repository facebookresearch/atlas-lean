/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DinilpotentDerivedLength

/-! # Extracting a finite counterexample from the derived-length refutation -/

open MathlibExt.GroupTheory.DinilpotentDerivedLengthKourovka5Problem17Wanted
open scoped Pointwise

example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (A B : Subgroup G) (α β : ℕ),
    (A : Set G) * (B : Set G) = Set.univ ∧ A.lowerCentralSeries α = ⊥ ∧
      B.lowerCentralSeries β = ⊥ ∧ Subgroup.derivedSeries G (α + β) ≠ ⊥ := by
  classical
  by_contra h
  apply dinilpotentDerivedLengthBound_refuted
  intro G inst fin A B α β hAB hA hB
  by_contra hD
  exact h ⟨G, inst, fin, A, B, α, β, hAB, hA, hB, hD⟩
