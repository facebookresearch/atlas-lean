/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec disjointConnectingPathsPlanarDec :=
  satDec_polyManyOneRed_disjointConnectingPathsPlanar

-- The same reduction must distinguish an empty formula, an empty clause, and missing input.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    disjointConnectingPathsPlanarDec (f (encodeCNF [])) = true ∧
    disjointConnectingPathsPlanarDec (f (encodeCNF [[]])) = false ∧
    disjointConnectingPathsPlanarDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_disjointConnectingPathsPlanar
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [CNFSat], satDec_of_decodeCNF_eq_none rfl⟩

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar
