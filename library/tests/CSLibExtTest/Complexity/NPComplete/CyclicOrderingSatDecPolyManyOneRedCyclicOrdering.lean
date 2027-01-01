/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CyclicOrderingSatDecPolyManyOneRedCyclicOrdering
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to CYCLIC ORDERING

The same reduction accepts a satisfiable formula, rejects a formula with incompatible clauses,
and rejects a truncated SAT encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.CyclicOrderingSatDecPolyManyOneRedCyclicOrdering

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

private def formula : CNF := [[(1, true), (7, true)], [(1, false)]]

private def inconsistent : CNF := formula ++ [[(7, false)]]

private theorem formula_sat : satDec (encodeCNF formula) = true := by
  apply (satDec_encodeCNF _).mpr
  refine ⟨fun n => decide (n = 7), ?_⟩
  intro cl hc
  simp only [formula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨7, true, by simp, by decide⟩
  · exact ⟨1, false, by simp, by decide⟩

private theorem inconsistent_unsat : satDec (encodeCNF inconsistent) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
  have forced (i : ℕ) (hi : [(i, false)] ∈ inconsistent) : v i = false := by
    obtain ⟨x, b, hx, hb⟩ := hv _ hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
    exact hb
  have h₁ := forced 1 (by simp [inconsistent, formula])
  have h₇ := forced 7 (by simp [inconsistent, formula])
  obtain ⟨x, b, hx, hb⟩ := hv [(1, true), (7, true)] (by simp [inconsistent, formula])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private theorem truncated_unsat : satDec [true] = false := by
  have h : [true] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    have hp : decodeCNF [true] = some φ := (decodeCNF_eq_some_iff _ _).mpr he.symm
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hp
  simp [satDec, h]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    cyclicOrderingDec (f (encodeCNF formula)) = true ∧
    cyclicOrderingDec (f (encodeCNF inconsistent)) = false ∧
    cyclicOrderingDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_cyclicOrdering
  exact ⟨f, hp, (hf _).symm.trans formula_sat, (hf _).symm.trans inconsistent_unsat,
    (hf _).symm.trans truncated_unsat⟩

end CSLibExtTest.Complexity.NPComplete.CyclicOrderingSatDecPolyManyOneRedCyclicOrdering
