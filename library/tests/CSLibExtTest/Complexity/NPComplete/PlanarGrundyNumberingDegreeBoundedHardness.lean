/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases for SAT to planar GRAPH GRUNDY NUMBERING with degree bounds

One reduction must distinguish the empty conjunction, a conjunction containing an empty clause,
and an empty bit string (which does not encode a formula).
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    planarGrundyNumberingDegreeBoundedDec (f (encodeCNF [])) = true ∧
    planarGrundyNumberingDegreeBoundedDec (f (encodeCNF [[]])) = false ∧
    planarGrundyNumberingDegreeBoundedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_planarGrundyNumberingDegreeBounded
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨σ, hσ⟩
  simpa using hσ [] (by simp)
