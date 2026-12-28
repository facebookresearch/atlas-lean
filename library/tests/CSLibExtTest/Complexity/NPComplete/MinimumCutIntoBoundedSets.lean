/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

open MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
open Cslib.CookLevin

-- The same polynomial map accepts every satisfiable input and rejects every nonmember.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    (∀ x ∈ SATLang, minimumCutIntoBoundedSetsDec (f x) = true) ∧
    (∀ x ∉ SATLang, minimumCutIntoBoundedSetsDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumCutIntoBoundedSets
  refine ⟨f, hf, ?_, ?_⟩ <;> intro x hx <;> simp [← h, satDec, hx]
