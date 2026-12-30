/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsHardness
import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to SOLVABILITY OF PEG SOLITAIRE ON GRAPHS

The reduction and the membership in NP give NP-completeness. One reduction map sends a satisfiable
clause to a solvable graph, and two contradictory unit clauses and every bit string that encodes no
formula to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.PegSolitaireOnGraphsHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

example : Cslib.Complexity.NPComplete pegSolitaireOnGraphsDec :=
  .mk pegSolitaireOnGraphs_mem_NP (.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_pegSolitaireOnGraphs)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pegSolitaireOnGraphsDec (f (encodeCNF [[(0, true), (1, false)]])) = true ∧
    pegSolitaireOnGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → pegSolitaireOnGraphsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pegSolitaireOnGraphs
  refine ⟨f, hf, (h _).symm.trans ?_, (h _).symm.trans ?_, fun x hx =>
    (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · refine (satDec_encodeCNF _).2 ⟨fun _ => true, fun c hc => ⟨0, true, ?_, rfl⟩⟩
    simp [List.mem_singleton.1 hc]
  · refine Bool.eq_false_iff.2 fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).1 hs
    have h1 : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have h2 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    exact Bool.noConfusion (h1.symm.trans h2)

end CSLibExtTest.Complexity.NPComplete.PegSolitaireOnGraphsHardness
