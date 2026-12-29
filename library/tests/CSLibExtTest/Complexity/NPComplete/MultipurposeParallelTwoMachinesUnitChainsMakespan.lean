/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction from SAT to `PMPM2|chains; pᵢ = 1|C_max` -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

-- With membership in NP, the reduction makes the scheduling problem NP-complete.
example : NPComplete multipurposeParallelTwoMachinesUnitChainsMakespanDec :=
  NPComplete.mk multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsMakespan)

-- The decision problem accepts exactly the codes of well-formed instances with a schedule.
private theorem dec_eq_true {x : List Bool} :
    multipurposeParallelTwoMachinesUnitChainsMakespanDec x = true ↔
      ∃ i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance, bitDecode x = some i ∧
        WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i := by
  unfold multipurposeParallelTwoMachinesUnitChainsMakespanDec
  cases bitDecode (α := MultipurposeParallelTwoMachinesUnitChainsMakespanInstance) x <;> simp

-- One polynomial-time map turns a formula into the code of a well-formed instance that has a
-- schedule within its bound exactly when the formula is satisfiable.
private theorem exists_map : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ x, satDec x = multipurposeParallelTwoMachinesUnitChainsMakespanDec (f x)) ∧
    ∀ φ : CNF, (∃ i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance,
      bitDecode (f (encodeCNF φ)) = some i ∧ WellFormed i ∧
        MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i) ↔ CNFSat φ := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsMakespan
  exact ⟨f, hf, h, fun φ => by
    rw [← dec_eq_true, ← h, DenseSAT.ToBinary.satDec_encodeCNF]⟩

-- `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁)` holds only when both variables are true.
private def satisfiable : CNF :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)]]

private theorem cnfSat_satisfiable : CNFSat satisfiable :=
  ⟨fun _ => true, by simp [satisfiable]⟩

-- With the clause `¬x₀ ∨ ¬x₁` no assignment is left.
private theorem not_cnfSat_cons : ¬ CNFSat ([(0, false), (1, false)] :: satisfiable) := by
  rintro ⟨v, hv⟩
  have h (a b : Bool) (h : [(0, a), (1, b)] ∈ [(0, false), (1, false)] :: satisfiable) :
      v 0 = a ∨ v 1 = b := by
    obtain ⟨x, c, hx, hc⟩ := hv _ h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl hc
    · exact .inr hc
  have h₁ := h false false (by simp)
  have h₂ := h true true (by simp [satisfiable])
  have h₃ := h false true (by simp [satisfiable])
  have h₄ := h true false (by simp [satisfiable])
  cases h₀ : v 0 <;> simp_all

-- The same map gives a scheduling instance with a schedule for the first formula and none for the
-- second, and it rejects a bit string that codes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∃ i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance,
      bitDecode (f (encodeCNF satisfiable)) = some i ∧ WellFormed i ∧
        MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i) ∧
    (¬ ∃ i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance,
      bitDecode (f (encodeCNF ([(0, false), (1, false)] :: satisfiable))) = some i ∧
        WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i) ∧
    multipurposeParallelTwoMachinesUnitChainsMakespanDec (f [true, true, false]) = false := by
  obtain ⟨f, hf, h, hφ⟩ := exists_map
  refine ⟨f, hf, (hφ _).mpr cnfSat_satisfiable, fun hi => not_cnfSat_cons ((hφ _).mp hi), ?_⟩
  -- The string announces two clauses and ends.
  have bad : [true, true, false] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he, show decodeCNF [true, true, false] = none from rfl] at hd
    contradiction
  simp [← h, satDec, bad]

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan
