/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : PlanarMonotoneRectilinearThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : PlanarMonotoneRectilinearThreeSatInstance) :
    planarMonotoneRectilinearThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ PlanarMonotoneRectilinearThreeSatFeasible i := by
  simp [planarMonotoneRectilinearThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : PlanarMonotoneRectilinearThreeSatInstance)
    (h : ¬ WellFormed i) : planarMonotoneRectilinearThreeSatDec (bitEncode i) = false := by
  simp [planarMonotoneRectilinearThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : planarMonotoneRectilinearThreeSatDec [true] = false := by
  have h : bitDecode (α := PlanarMonotoneRectilinearThreeSatInstance) [true] = none := rfl
  simp [planarMonotoneRectilinearThreeSatDec, h]

/-- One variable on the interval `[0, 1]` and the positive clause `(x₀)` at height `1`, with
its leg at `x = 0`. -/
private abbrev I : PlanarMonotoneRectilinearThreeSatInstance :=
  (1, [[(0, true)]], [(0, 1)], [1], [[0]])

/-- A positive clause lies above the line, a negative one below. -/
example : side I 0 = true := rfl

example : side (1, [[(0, false)]], [(0, 1)], [1], [[0]]) 0 = false := rfl

/-- The representation reads the clause, interval, height and leg of each index. -/
example : clause I 0 = [(0, true)] ∧ varInterval I 0 = (0, 1) ∧ height I 0 = 1 ∧ leg I 0 0 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The instance is a crossing-free monotone rectilinear representation, and `x₀ = true`
satisfies the clause. -/
example : planarMonotoneRectilinearThreeSatDec (enc I) = true := by
  refine (accepts_encoding _).2 ⟨?_, [true], rfl, ?_⟩
  · unfold WellFormed IsMonotoneRectilinearRepresentation side clause varInterval height leg
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, ?_, ?_⟩
    · -- one clause with one leg: two different legs do not exist
      intro c hc c' hc' _ j hj j' hj' hne
      simp at hc hc'
      subst hc hc'
      simp at hj hj'
      subst hj hj'
      exact absurd rfl hne
    · -- one clause: two different clauses do not exist
      intro c hc c' hc' hcc'
      simp at hc hc'
      omega
  unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  decide

/-- A clause mixing a positive and a negative literal is not monotone, so the instance is
rejected. -/
example : planarMonotoneRectilinearThreeSatDec
    (enc (2, [[(0, true), (1, false)]], [(0, 1), (2, 3)], [1], [[0, 2]])) = false :=
  rejects_malformed _ fun h => absurd h.2.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSat
