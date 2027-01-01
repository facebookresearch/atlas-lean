/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HypergraphPlanarSupport
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

open MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

private theorem support_hard : Cslib.Complexity.NPHard hypergraphPlanarSupportDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_hypergraphPlanarSupport

-- The same map must handle a truncated formula, an empty clause, and a satisfied
-- negative literal. The first two are different reasons for rejection.
private theorem boundary_cases : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    hypergraphPlanarSupportDec (f []) = false ∧
    hypergraphPlanarSupportDec (f (encodeCNF [[]])) = false ∧
    hypergraphPlanarSupportDec (f (encodeCNF [[(0, false)]])) = true := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hypergraphPlanarSupport
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  refine ⟨satDec_of_decodeCNF_eq_none rfl, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF, satDec_encodeCNF]
  constructor
  · rintro ⟨a, h⟩
    simp at h
  · exact ⟨fun _ => false, by simp⟩
