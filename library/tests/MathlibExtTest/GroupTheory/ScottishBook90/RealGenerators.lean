/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90.RealGenerators

open LieAlgebra Set

example (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsSemisimple ℝ L] :
    ∃ x y : L, ∀ v : L, v ∈ Submodule.span ℝ (range (adBracketFamily x y)) := by
  obtain ⟨x, y, h⟩ := exists_span_adBracketFamily_real L
  exact ⟨x, y, Submodule.eq_top_iff'.mp h⟩
