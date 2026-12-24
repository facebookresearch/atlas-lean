/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteSeries.MarkedWreath
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Tests for the marked extension -/

open LocallyFiniteSeries

-- In the first nontrivial case the section is faithful even as a map into the full group.
example : ∃ (F : Type) (_ : Group F), Finite F ∧ Group.IsPerfect F ∧
    ∃ f : alternatingGroup (Fin 5) →* F, Function.Injective f ∧
      ∃ B : Subgroup F, SimpleStep B ⊤ ∧ f.range ≤ B := by
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  obtain ⟨F, gF, hF, hp, P, B, π, s, hPB, hB, hs, _⟩ :=
    exists_marked_extension (alternatingGroup (Fin 5))
  refine ⟨F, gF, hF, hp, P.subtype.comp s, ?_, B, hB, ?_⟩
  · exact P.subtype_injective.comp (Function.LeftInverse.injective (f := s) (g := π) hs)
  · rintro _ ⟨x, rfl⟩
    exact hPB.1 (s x).property
