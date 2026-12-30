/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthCubic
import CSLibExt.Complexity.NPComplete.TreewidthCubicMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction of SAT to TREEWIDTH OF CUBIC GRAPHS

With `MetaMathlibExt.Complexity.NPComplete.TreewidthCubic.treewidthCubic_mem_NP`, the reduction
`MetaMathlibExt.Complexity.NPComplete.TreewidthCubic.satDec_polyManyOneRed_treewidthCubic` makes
TREEWIDTH OF CUBIC GRAPHS NP-complete. The reduction sends a satisfiable formula to a yes-instance
and an unsatisfiable formula and an undecodable bit string to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthCubic

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

example : Cslib.Complexity.NPComplete treewidthCubicDec :=
  ⟨treewidthCubic_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_treewidthCubic⟩

-- `¬y₀ ∧ (¬y₀ ∨ y₁)`, satisfied by making every variable false.
private def allFalse : CNF := [[(0, false)], [(0, false), (1, true)]]

-- `y₁ ∧ ¬y₁`.
private def contradiction : CNF := [[(1, true)], [(1, false)]]

private theorem allFalse_sat : CNFSat allFalse := by
  refine ⟨fun _ => false, fun c hc => ?_⟩
  simp only [allFalse, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨0, false, by simp, rfl⟩

private theorem contradiction_unsat : ¬CNFSat contradiction := by
  rintro ⟨v, hv⟩
  obtain ⟨i, p, hi, hp⟩ := hv [(1, true)] (by simp [contradiction])
  obtain ⟨j, b, hj, hb⟩ := hv [(1, false)] (by simp [contradiction])
  simp only [List.mem_singleton, Prod.mk.injEq] at hi hj
  rw [hi.1, hi.2] at hp
  rw [hj.1, hj.2] at hb
  rw [hp] at hb
  exact Bool.noConfusion hb

-- The reduction separates the two formulas and rejects a bit string that stops after one bit.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    treewidthCubicDec (f (encodeCNF allFalse)) = true ∧
    treewidthCubicDec (f (encodeCNF contradiction)) = false ∧
    treewidthCubicDec (f [true]) = false := by
  obtain ⟨f, hpoly, hcorrect⟩ := satDec_polyManyOneRed_treewidthCubic
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    exact allFalse_sat
  · rw [← hcorrect, Bool.eq_false_iff]
    exact fun h => contradiction_unsat ((satDec_encodeCNF _).mp h)
  · rw [← hcorrect]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthCubic
