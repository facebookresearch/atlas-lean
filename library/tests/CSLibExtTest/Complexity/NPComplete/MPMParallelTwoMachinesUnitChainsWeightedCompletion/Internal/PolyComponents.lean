/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents

/-!
Smoke tests for the polynomial-time bitstring primitives in `Internal.PolyComponents`:
- `subst4Eval` on the empty template and all six prefix-free tokens;
- `descRuns` for sizes `0`, `1`, and `2` in both multiplicity modes;
- `gridVE` for zero dimensions and a `1 x 2` grid;
- `portGridFn` on the empty graph and a 3-vertex single-edge graph via `portGridFn_encodeE`;
- type checks for `isPolyTime_unaryToBin`, `isPolyTime_maskToArcs`, and `isPolyTime_portGridFn`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- `subst4Eval`: empty template and four-block prefix-free expansion.
example : subst4Eval [true] [false] [true, true] [false, false] [] = [] := rfl

example : subst4Eval [true] [false] [true, true] [false, false]
    (tokF ++ tokT ++ tok1 ++ tok2 ++ tok3 ++ tok4) =
    [false, true, true, false, true, true, false, false] := rfl

-- `descRuns`: zero and small positive sizes.
example : descRuns false 0 = [] := rfl
example : descRuns true 0 = [] := rfl
example : descRuns false 2 = [true, false, true, false, false, false] := rfl
example : descRuns true 1 = [false, false, false] := rfl

-- `gridVE`: degenerate zero dimensions and a `1 × 2` grid.
example : gridVE 0 3 = [] := rfl
example : gridVE 3 0 = [] := rfl
example : gridVE 1 2 = [false, false, true, false, false, true, false, false] := rfl

-- `portGridFn`: empty graph and single-edge graph via `portGridFn_encodeE`.
example : portGridFn (encodeE 0 []) = [] := by
  rw [portGridFn_encodeE]; rfl

example : portGridFn (encodeE 3 [(0, 1)]) =
    portRecord 0 0 0 1 ++ portRecord 1 0 0 1 ++ portRecord 2 0 0 1 := by
  rw [portGridFn_encodeE]; rfl

-- Polynomial-time witnesses typecheck.
example : IsPolyTime (fun xs : List Bool => Computability.encodeNat xs.length) :=
  isPolyTime_unaryToBin

example : IsPolyTime
    (fun bs : List Bool => MetaMathlibExt.BitstringEncoding.bitEncode (arcsFrom 0 bs)) :=
  isPolyTime_maskToArcs

example : IsPolyTime portGridFn := isPolyTime_portGridFn

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
