/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridHardness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness

/-!
Tests for the polynomial-time reduction from 3SAT to DOMINATING SET on partial grid graphs:
verifies the public theorem type, checks Stage-1 padding and Stage-2 header parsing on empty,
dangling-bit, satisfiable, and unsatisfiable dense CNF encodings, and confirms grid well-formedness
and feasibility equivalences on concrete formulas.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid

example : Cslib.Complexity.PolyManyOneRed
    Cslib.Complexity.Karp.sat3Dec dominatingSetPartialGridDec :=
  sat3Dec_polyManyOneRed_dominatingSetPartialGrid

-- Empty and dangling-bit inputs decode to the empty formula and map to the trivial yes-instance.
example : padDense [] = [] := rfl
example : padDense [true] = [] := rfl
example : bitDecode (α := DominatingSetInstance) (emitGrid (padDense [])) =
    some trivialYesInstance := by
  change bitDecode (bitEncode trivialYesInstance) = some trivialYesInstance
  exact bitDecode_bitEncode trivialYesInstance
example : WellFormed trivialYesInstance ∧ DominatingSetFeasible trivialYesInstance :=
  ⟨trivialYes_wellFormed, trivialYes_feasible⟩

-- Single-clause formula `(x₀)`: encoded as `10 00` (`[true, false, false, false]`).
-- `n = 4 / 2 = 2`, `m = 1`, padded bits `[true, false, false, false]` (2 vars -> 4 literal rails).
example : padDense [true, false, false, false] =
    [true, true, false, true, false, true, false, false, false] := rfl

example : parseHeader (padDense [true, false, false, false]) =
    some (2, 1, [true, false, false, false]) := rfl

example : WellFormed (gridInstance 1 2 [true, false, false, false]) :=
  gridInstance_wellFormed (by omega) (by omega) _

example : DominatingSetFeasible (gridInstance 1 2 (paddedBits 2 [[some true]])) :=
  (gridInstance_feasible_iff (φ := [[some true]]) (n := 2) (by decide) (by decide)
    (by decide)).mpr ⟨[true], fun c hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨0, true, rfl, rfl⟩⟩

-- Unsatisfiable 1-variable formula `(x₀) ∧ (¬x₀)`: encoded as `10 00 11 00`.
example : ¬ DominatingSetFeasible
    (gridInstance 2 1 (paddedBits 1 [[some true], [some false]])) := by
  intro h
  obtain ⟨a, ha⟩ := (gridInstance_feasible_iff (φ := [[some true], [some false]]) (n := 1)
    (by decide) (by decide) (by decide)).mp h
  obtain ⟨j1, b1, hj1, ha1⟩ := ha [some true] (by simp)
  obtain ⟨j2, b2, hj2, ha2⟩ := ha [some false] (by simp)
  have h1 : j1 = 0 ∧ b1 = true := by
    cases j1 with
    | zero => simp at hj1; exact ⟨rfl, hj1⟩
    | succ k => simp at hj1
  have h2 : j2 = 0 ∧ b2 = false := by
    cases j2 with
    | zero => simp at hj2; exact ⟨rfl, hj2⟩
    | succ k => simp at hj2
  rw [h1.1, h1.2] at ha1
  rw [h2.1, h2.2] at ha2
  rw [ha1] at ha2
  cases ha2

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
