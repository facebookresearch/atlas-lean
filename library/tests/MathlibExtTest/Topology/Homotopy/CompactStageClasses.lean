/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CompactStageClasses
import Mathlib.Tactic

noncomputable section
open Set HomotopyUnion Topology CategoryTheory Limits

-- Compact capture gives one stage for a whole compactly parametrized continuous family.
example {P X : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace X] [T1Space X]
    (S : ℕ →o Set X) (h : ⋃ i, S i = univ) (w : IsCoherentWith (range S)) (f : C(P, X)) :
    ∃ i, ∃ g : C(P, S i), (ContinuousMap.subtypeVal _).comp g = f := by
  obtain ⟨i, inc⟩ := capture S h w (range f) (isCompact_range f.continuous)
  exact ⟨i, ⟨fun p ↦ ⟨f p, inc (mem_range_self p)⟩, f.continuous.subtype_mk _⟩, rfl⟩

end
