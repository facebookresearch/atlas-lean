/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.StaticSingleAssignment
import Mathlib.Tactic.FinCases

/-!
# Tests for static single assignment form

A loop-header fixture tests instruction order, dominance, strictness, pruned form, and simultaneous
φ-execution. A diamond fixture tests necessary φ-functions and minimal SSA.
-/

namespace Cslib.StaticAnalysis.SSA.Tests

/-! ### A loop-header swap -/

/-- The entry reaches a loop header, which has a back edge to itself. -/
def swapGraph : Digraph Bool := ⟨fun _ target => target = true⟩

/-- The first φ-function keeps the first entry value on entry and reads the second φ-target on the
back edge. -/
def firstSource (predecessor : Bool) : Fin 4 := if predecessor then 3 else 0

/-- The second φ-function keeps the second entry value on entry and reads the first φ-target on the
back edge. -/
def secondSource (predecessor : Bool) : Fin 4 := if predecessor then 2 else 1

/-- A small SSA program with two ordinary definitions, two φ-definitions, and two ordinary uses. -/
def swapProgram : Program Bool Bool (Fin 4) where
  graph := swapGraph
  entry := false
  reachable block := by
    cases block
    · exact ⟨[false], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween]⟩
    · exact ⟨[false, true], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween, swapGraph]⟩
  sourceName staticVar := staticVar = 1 ∨ staticVar = 3
  instructions block := if block then
    [.phi 2 firstSource, .phi 3 secondSource, .ordinary [2] [], .ordinary [3] []]
  else
    [.ordinary [] [0], .ordinary [] [1]]
  phisAtHead block i j hij hj := by
    cases block <;> fin_cases i <;> fin_cases j <;> simp_all [Instruction.IsPhi]

/-- The four definition occurrences of `swapProgram`. -/
def swapDef0 : swapProgram.Definition :=
  ⟨⟨false, ⟨0, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]⟩⟩

def swapDef1 : swapProgram.Definition :=
  ⟨⟨false, ⟨1, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]⟩⟩

def swapDef2 : swapProgram.Definition :=
  ⟨⟨true, ⟨0, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]⟩⟩

def swapDef3 : swapProgram.Definition :=
  ⟨⟨true, ⟨1, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]⟩⟩

/-- The two ordinary use occurrences of the φ-results. -/
def swapUse2 : swapProgram.Use :=
  ⟨⟨true, ⟨2, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.ordinaryUses]⟩⟩

def swapUse3 : swapProgram.Use :=
  ⟨⟨true, ⟨3, by simp [swapProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, swapProgram, Instruction.ordinaryUses]⟩⟩

/-- Each of the four static variables has exactly one definition occurrence. -/
theorem swap_isSSA : swapProgram.IsSSA := by
  constructor
  · rintro ⟨⟨block, instruction⟩, target⟩ ⟨⟨block', instruction'⟩, target'⟩ h
    cases block <;> cases block' <;> fin_cases instruction <;> fin_cases instruction' <;>
      fin_cases target <;> fin_cases target' <;>
      simp_all [Program.Definition.staticVar, Program.InstructionOccurrence.data, swapProgram,
        Instruction.definitions]
    all_goals rfl
  · intro staticVar
    fin_cases staticVar
    · exact ⟨swapDef0, rfl⟩
    · exact ⟨swapDef1, rfl⟩
    · exact ⟨swapDef2, rfl⟩
    · exact ⟨swapDef3, rfl⟩

/-- Values before the loop back edge. -/
def before (staticVar : Fin 4) : Nat :=
  if staticVar = 0 then 10 else if staticVar = 1 then 20 else if staticVar = 2 then 1 else 2

/-- Both φ-targets are swapped from the same pre-state. -/
def after (staticVar : Fin 4) : Nat :=
  if staticVar = 0 then 10 else if staticVar = 1 then 20 else if staticVar = 2 then 2 else 1

/-- The φ-functions swap in parallel: the first target gets the old second target, and vice versa. -/
example : swapProgram.ParallelPhiStep true true before after := by
  constructor
  · rfl
  constructor
  · rintro ⟨block, instruction⟩ target source hblock hdata
    simp only [Program.InstructionOccurrence.block] at hblock
    subst block
    fin_cases instruction
    · change Instruction.phi 2 firstSource = Instruction.phi target source at hdata
      injection hdata with htarget hsource
      subst target
      subst source
      simp [firstSource, before, after]
    · change Instruction.phi 3 secondSource = Instruction.phi target source at hdata
      injection hdata with htarget hsource
      subst target
      subst source
      simp [secondSource, before, after]
    · simp [Program.InstructionOccurrence.data, swapProgram] at hdata
    · simp [Program.InstructionOccurrence.data, swapProgram] at hdata
  · intro staticVar hnotTarget
    fin_cases staticVar
    · rfl
    · rfl
    · exfalso
      apply hnotTarget
      exact ⟨⟨true, ⟨0, by simp [swapProgram]⟩⟩, firstSource, rfl, rfl⟩
    · exfalso
      apply hnotTarget
      exact ⟨⟨true, ⟨1, by simp [swapProgram]⟩⟩, secondSource, rfl, rfl⟩

/-- The entry strictly and immediately dominates the loop header. -/
example : swapProgram.ImmediatelyDominates false true := by
  constructor
  · exact ⟨swapProgram.entry_dominates true, by decide⟩
  · intro other hother hne
    cases other
    · exact absurd rfl hne
    · exact absurd rfl hother.2

/-- The loop-header fixture satisfies the dominance property. -/
theorem swap_dominanceProperty : swapProgram.DominanceProperty := by
  constructor
  · rintro ⟨⟨definitionBlock, definitionInstruction⟩, definitionTarget⟩
      ⟨⟨useBlock, useInstruction⟩, useIndex⟩ hstaticVar
    cases definitionBlock <;> cases useBlock <;>
      fin_cases definitionInstruction <;> fin_cases useInstruction <;>
      fin_cases definitionTarget <;> fin_cases useIndex <;>
      simp_all [Program.Definition.staticVar, Program.Definition.block,
        Program.Definition.instructionIndex, Program.Use.staticVar, Program.Use.block,
        Program.Use.instructionIndex, Program.InstructionOccurrence.data,
        Program.InstructionOccurrence.block, Program.InstructionOccurrence.index, swapProgram,
        Instruction.definitions, Instruction.ordinaryUses]
  · intro definition instruction target source hsource predecessor hedge hstaticVar
    rcases instruction with ⟨instructionBlock, instructionIndex⟩
    cases instructionBlock
    · fin_cases instructionIndex <;>
        simp [Program.InstructionOccurrence.data, swapProgram] at hsource
    · fin_cases instructionIndex
      · change Instruction.phi 2 firstSource = Instruction.phi target source at hsource
        injection hsource with htarget hsource
        subst target
        subst source
        cases predecessor
        · have heq : definition = swapDef0 := swap_isSSA.1 (by
            simpa [firstSource, swapDef0, Program.Definition.staticVar,
              Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]
              using hstaticVar)
          subst definition
          exact swapProgram.dominates_refl false
        · have heq : definition = swapDef3 := swap_isSSA.1 (by
            simpa [firstSource, swapDef3, Program.Definition.staticVar,
              Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]
              using hstaticVar)
          subst definition
          exact swapProgram.dominates_refl true
      · change Instruction.phi 3 secondSource = Instruction.phi target source at hsource
        injection hsource with htarget hsource
        subst target
        subst source
        cases predecessor
        · have heq : definition = swapDef1 := swap_isSSA.1 (by
            simpa [secondSource, swapDef1, Program.Definition.staticVar,
              Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]
              using hstaticVar)
          subst definition
          exact swapProgram.dominates_refl false
        · have heq : definition = swapDef2 := swap_isSSA.1 (by
            simpa [secondSource, swapDef2, Program.Definition.staticVar,
              Program.InstructionOccurrence.data, swapProgram, Instruction.definitions]
              using hstaticVar)
          subst definition
          exact swapProgram.dominates_refl true
      · simp [Program.InstructionOccurrence.data, swapProgram] at hsource
      · simp [Program.InstructionOccurrence.data, swapProgram] at hsource

/-- The loop-header fixture is strict: within-block uses follow their φ-definitions, and incoming
φ-sources are defined by the end of each predecessor. -/
example : swapProgram.Strict :=
  (swapProgram.strict_iff_dominanceProperty swap_isSSA).2 swap_dominanceProperty

/-- Both φ-results have ordinary users, so the fixture is pruned. -/
example : swapProgram.Pruned := by
  rintro ⟨⟨block, instruction⟩, target⟩ hphi
  cases block
  case false =>
    fin_cases instruction <;> fin_cases target <;>
      simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, swapProgram,
        Instruction.IsPhi] at hphi
  case true =>
    fin_cases instruction
    · fin_cases target
      exact ⟨swapDef2, Relation.ReflTransGen.refl, swapUse2, rfl⟩
    · fin_cases target
      exact ⟨swapDef3, Relation.ReflTransGen.refl, swapUse3, rfl⟩
    · fin_cases target
    · fin_cases target

/-! ### A negative within-block order case -/

/-- One block containing `use x; define x`: the use precedes the only definition. -/
def useBeforeDef : Program Unit Unit Unit where
  graph := ⟨fun _ _ => False⟩
  entry := ()
  reachable _ := ⟨[()], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween]⟩
  sourceName _ := ()
  instructions _ := [.ordinary [()] [], .ordinary [] [()]]
  phisAtHead _ i j hij hj := by
    fin_cases j <;> simp_all [Instruction.IsPhi]

/-- A use before its only definition in the same block is not strict. -/
example : ¬useBeforeDef.Strict := by
  rintro ⟨hordinary, -⟩
  let use : useBeforeDef.Use :=
    ⟨⟨(), ⟨0, by simp [useBeforeDef]⟩⟩,
      ⟨0, by simp [Program.InstructionOccurrence.data, useBeforeDef,
        Instruction.ordinaryUses]⟩⟩
  obtain ⟨⟨⟨⟨⟩, instruction⟩, target⟩, -, hbefore⟩ :=
    hordinary use [()] (by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween])
  fin_cases instruction
  · fin_cases target
  · fin_cases target
    simp [Program.Definition.block, Program.Definition.instructionIndex,
      Program.Use.instructionIndex, Program.InstructionOccurrence.block,
      Program.InstructionOccurrence.index, use, useBeforeDef] at hbefore

/-! ### A necessary φ-function in a diamond -/

/-- A diamond: the entry branches to blocks `1` and `2`, which reconverge at block `3`. -/
def diamondGraph : Digraph (Fin 4) := ⟨fun source target =>
  (source = 0 ∧ target = 1) ∨ (source = 0 ∧ target = 2) ∨
    (source = 1 ∧ target = 3) ∨ (source = 2 ∧ target = 3)⟩

/-- Select the version defined on the predecessor branch. -/
def diamondSource (predecessor : Fin 4) : Fin 3 := if predecessor = 1 then 0 else 1

/-- Two branch assignments and their φ-function at the first convergence block. -/
def diamondProgram : Program (Fin 4) Unit (Fin 3) where
  graph := diamondGraph
  entry := 0
  reachable block := by
    fin_cases block
    · exact ⟨[0], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween]⟩
    · exact ⟨[0, 1], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween, diamondGraph]⟩
    · exact ⟨[0, 2], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween, diamondGraph]⟩
    · exact ⟨[0, 1, 3], by simp [Digraph.IsPathBetween, Digraph.IsWalkBetween, diamondGraph]⟩
  sourceName _ := ()
  instructions block := if block = 1 then [.ordinary [] [0]]
    else if block = 2 then [.ordinary [] [1]]
    else if block = 3 then [.phi 2 diamondSource, .ordinary [2] []]
    else []
  phisAtHead block i j hij hj := by
    fin_cases block <;> fin_cases i <;> fin_cases j <;> simp_all [Instruction.IsPhi]

/-- The φ-definition at the join block. -/
def diamondPhi : diamondProgram.Definition :=
  ⟨⟨3, ⟨0, by simp [diamondProgram]⟩⟩,
    ⟨0, by simp [Program.InstructionOccurrence.data, diamondProgram, Instruction.definitions]⟩⟩

/-- The join block is the first convergence of nonempty paths from the two assignment blocks, so
its φ-function is necessary. -/
theorem diamondPhi_necessary : diamondProgram.NecessaryPhi diamondPhi := by
  constructor
  · simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, diamondProgram,
      diamondPhi, Instruction.IsPhi]
  · change 3 ∈ (Cslib.Algorithms.Lean.joinSets diamondGraph
      (diamondProgram.assignmentBlocks ())).1
    rw [Cslib.Algorithms.Lean.mem_joinSets_fst_iff]
    refine ⟨1, ?_, 2, ?_, 1, 2, [1], [2], ?_⟩
    · exact ⟨⟨⟨1, ⟨0, by simp [diamondProgram]⟩⟩,
        ⟨0, by simp [Program.InstructionOccurrence.data, diamondProgram,
          Instruction.definitions]⟩⟩, rfl, by
          simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, diamondProgram,
            Instruction.IsPhi], rfl⟩
    · exact ⟨⟨⟨2, ⟨0, by simp [diamondProgram]⟩⟩,
        ⟨0, by simp [Program.InstructionOccurrence.data, diamondProgram,
          Instruction.definitions]⟩⟩, rfl, by
          simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, diamondProgram,
            Instruction.IsPhi], rfl⟩
    · simp [diamondGraph]

/-- The diamond fixture is minimal because its only φ-function is necessary. -/
example : diamondProgram.Minimal := by
  rintro ⟨⟨block, instruction⟩, target⟩ hphi
  fin_cases block
  · fin_cases instruction
  · fin_cases instruction
    fin_cases target
    simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, diamondProgram,
      Instruction.IsPhi] at hphi
  · fin_cases instruction
    fin_cases target
    simp [Program.Definition.IsPhi, Program.InstructionOccurrence.data, diamondProgram,
      Instruction.IsPhi] at hphi
  · fin_cases instruction
    · fin_cases target
      simpa [diamondPhi] using diamondPhi_necessary
    · fin_cases target

end Cslib.StaticAnalysis.SSA.Tests
