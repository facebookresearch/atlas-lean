/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassMemNP
import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP

/-!
# Tests for the sparse 3D spin glass verifier and its seeded sums
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame polyFirstFrame
  polyAfterFrame)
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass
open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
  (total total_decode polyTotal)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

example : threeDimensionalIsingSpinGlassDec ∈ Cslib.Complexity.NP :=
  threeDimensionalIsingSpinGlass_mem_NP

-- Empty sums preserve the seed; noncanonical payloads are read by value, with multiplicity.
private theorem sumNats {xs : List Bool} {ns : List ℕ} (h : bitDecode xs = some ns) :
    decodeNat (total (fun _ b => b) [] xs [true]) = 1 + ns.sum := by
  simpa [show decodeNat [true] = 1 from rfl] using
    total_decode h (g := fun _ b => b) (c := []) (seed := [true]) (f := id)
      (fun _ _ hb => Option.some.inj hb)

example : decodeNat (total (fun _ b => b) [] [] [true]) = 1 :=
  sumNats (ns := []) rfl

example : decodeNat (total (fun _ b => b) [] (delimit [false] ++ delimit [false, true]) [true]) =
    5 := sumNats (ns := [2, 2]) rfl

-- Counting frames emits one bit even on an empty payload, attaining the allowed overhead.
example : IsPolyTime fun x => total (fun _ _ => [true]) (firstFrame x) (afterFrame x) [] :=
  polyTotal (polyConst [true]) (by simp) polyFirstFrame polyAfterFrame (polyConst [])

-- A zero-volume box and an arbitrarily large empty box both have energy zero.
example (d : ℕ) :
    verify (bitEncode (((d, d, d), [], 0, 0) : ThreeDimensionalIsingSpinGlassInstance), []) =
      true := by
  rw [verify_iff (bitDecode_bitEncode _)]
  simp [WellFormed, energy, intOf]

private abbrev u : Site := ((0, 0), 0)
private abbrev v : Site := ((0, 0), 1)
private abbrev pair : ThreeDimensionalIsingSpinGlassInstance :=
  ((1, 1, 2), [(u, v, 5, 6)], 8, 9)

-- Coupling and threshold both equal -1. One positive endpoint attains the bound.
example : verify (bitEncode pair, bitEncode [u]) = true := by
  rw [verify_iff (bitDecode_bitEncode _)]
  constructor
  · simp [WellFormed, InBox, u, v, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
      Nat.covBy_iff_add_one_eq, intOf]
  · decide

-- Aligned endpoints miss the same bound.
example : verify (bitEncode pair, []) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _)]
  exact fun h => (by decide : ¬ energy pair (assignment []) ≤ intOf pair.2.2) h.2

-- Two occurrences of one unordered edge are invalid even when both couplings are zero.
example : verify (bitEncode (((1, 1, 2), [(u, v, 0, 0), (v, u, 0, 0)], 0, 0) :
    ThreeDimensionalIsingSpinGlassInstance), []) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _)]
  intro h
  have hn := h.1.2
  simp at hn

-- A noncanonical final coordinate still marks the same site.
example :
    assignment (delimit (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ [false])) ((0, 0), 2) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassMemNP
