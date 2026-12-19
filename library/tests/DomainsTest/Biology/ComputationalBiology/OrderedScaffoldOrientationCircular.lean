/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationCircularReduction

/-!
# Tests for the INDEPENDENT-SET to circular-genome OOS reduction

Concrete instances of `CircularReduction`: the codes of the circular genome, the edges of an
encoded graph, the whole OOS instance of a graph with one edge, the total code value under
strands on the path `0 — 1 — 2` (an independent set reaches the bound, a set containing an edge
does not), the image of malformed input, and the decoding of the image of a well-formed input.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationCircular

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

/-! ### The instance -/

example : CircularReduction.genomeCodes 1 =
    [(0, 1, 0, 0), (1, 2, 0, 0), (2, 3, 0, 0), (0, 3, 0, 0)] := by
  decide

example : CircularReduction.natGenome 0 2 = ⟨0, 2, none, none, by decide⟩ := by
  decide

/-- The pair bits of the path `0 — 1 — 2`, for the pairs `(0, 2)`, `(0, 1)` and `(1, 2)`. -/
abbrev pathBits : List Bool := [false, true, true]

example : pairs 3 = [(0, 2), (0, 1), (1, 2)] := by decide

example : CircularReduction.edges 3 pathBits = [(0, 1), (1, 2)] := by decide

example : CircularReduction.oosOf 1 2 [true] =
    ([(0, 1, 0, 0), (1, 2, 0, 0), (2, 3, 0, 0), (3, 4, 0, 0), (0, 4, 0, 0)],
      [((1, 2, 1, 2), 1), ((0, 1, 1, 1), 1), ((0, 2, 1, 1), 1), ((0, 1, 1, 2), 2),
        ((0, 2, 1, 2), 2)], 4) := by
  decide

/-! ### Total code values under strands -/

/-- The bound of the path with `k = 2` is `2 · 2 + 2 · 2`. -/
example : (CircularReduction.oosOf 2 3 pathBits).2.2 = 8 := by decide

/-- Selecting the independent set `{0, 2}` (the scaffolds `1` and `3` against the reference `0`)
reaches the bound. -/
example : (((CircularReduction.oosOf 2 3 pathBits).2.1).map
    (CircularReduction.codeVal fun x => decide (x = 1 ∨ x = 3))).sum = 8 := by
  decide

/-- Selecting all three vertices, with the two edges inside, gives `2 · 3 + 0` only. -/
example : (((CircularReduction.oosOf 2 3 pathBits).2.1).map
    (CircularReduction.codeVal fun x => decide (x ≠ 0))).sum = 6 := by
  decide

/-- Selecting no vertex gives `0 + 2 · 2`. -/
example : (((CircularReduction.oosOf 2 3 pathBits).2.1).map
    (CircularReduction.codeVal fun _ => true)).sum = 4 := by
  decide

/-! ### The map on bit strings -/

example : CircularReduction.reduceCircOOS [] = [] := by decide

/-- A graph on two vertices given with no pair bit is malformed. -/
example : CircularReduction.reduceCircOOS (encodeKG 1 2 []) = [] := by decide

example : bitDecode (α := OOSInstance) (CircularReduction.reduceCircOOS (encodeKG 1 2 [true])) =
    some (CircularReduction.oosOf 1 2 [true]) := by
  have h : CircularReduction.reduceCircOOS (encodeKG 1 2 [true]) =
      bitEncode (CircularReduction.oosOf 1 2 [true]) := by
    unfold CircularReduction.reduceCircOOS
    rw [decodeKG_eq_some_iff.2 rfl]
    exact ite_eq_left (by decide)
  rw [h, bitDecode_bitEncode]

end DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationCircular
