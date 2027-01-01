/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatNPComplete
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat

/-!
# Planar monotone rectilinear 3SAT: the reduction on bitstrings

The same polynomial-time reduction must preserve a satisfiable monotone triple,
contradictory triples, and an invalid variable bound.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat
open MetaMathlibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSat
  (planarMonotoneRectilinearThreeSat_npComplete planarMonotoneRectilinearThreeSatDec)

example : Cslib.Complexity.NPComplete planarMonotoneRectilinearThreeSatDec :=
  planarMonotoneRectilinearThreeSat_npComplete

private def input (n : ℕ) (signs : List Bool) : List Bool :=
  bitEncode (α := MonotoneThreeSatInstance) (n, signs.map fun s => [(0, s), (0, s), (0, s)])

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    planarMonotoneRectilinearThreeSatDec (f (input 1 [true])) = true ∧
    planarMonotoneRectilinearThreeSatDec (f (input 1 [true, false])) = false ∧
    planarMonotoneRectilinearThreeSatDec (f (input 0 [true])) = false := by
  obtain ⟨f, hf, he⟩ := planarMonotoneRectilinearThreeSat_npComplete.2 _
    monotoneThreeSat_npComplete.1
  have accepts (i : MonotoneThreeSatInstance) : monotoneThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ MonotoneThreeSatFeasible i := by
    simp [monotoneThreeSatDec, bitDecode_bitEncode]
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← he] <;> unfold input
  · rw [accepts]
    exact ⟨by simp [WellFormed], [true], rfl, by simp⟩
  · rw [Bool.eq_false_iff, Ne, accepts]
    rintro ⟨_, a, _, ha⟩
    simp at ha
  · rw [Bool.eq_false_iff, Ne, accepts]
    simp [WellFormed]
