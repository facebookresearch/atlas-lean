/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanMemNP

/-!
# Tests for GEOMETRIC TRAVELING SALESMAN certificates
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman

open MetaMathlibExt.BitstringEncoding

example : geometricTravelingSalesmanDec ∈ Cslib.Complexity.NP := geometricTravelingSalesman_mem_NP

private def accepts (P : List Site) (B : ℕ) (tour lengths : List ℕ) :=
  verify (bitEncode (P, B), bitEncode (tour, lengths))

-- From (-1, 0) to (2, -4), squared distance 25. Neither leg may be overcharged.
private def triangleLeg : List Site := [((0, 1), (0, 0)), ((2, 0), (0, 4))]

example : accepts triangleLeg 10 [1, 0] [5, 5] = true := by decide
example : accepts triangleLeg 11 [1, 0] [5, 6] = false := by decide
example : accepts triangleLeg 9 [1, 0] [5, 5] = false := by decide

-- A unit diagonal costs two, including on the closing edge.
private def diagonal : List Site := [((0, 0), (0, 0)), ((1, 0), (1, 0))]

example : accepts diagonal 4 [0, 1] [2, 2] = true := by decide
example : accepts diagonal 4 [0, 1] [2, 1] = false := by decide
example : accepts diagonal 4 [0, 1] [2] = false := by decide
example : accepts diagonal 4 [0, 0] [0, 0] = false := by decide
example : accepts diagonal 4 [0, 2] [0, 0] = false := by decide

-- A correct total alone does not justify assigning lengths to the wrong edges.
private def three : List Site := ((1, 0), (0, 0)) :: diagonal

example : accepts three 4 [0, 1, 2] [1, 2, 1] = true := by decide
example : accepts three 4 [0, 1, 2] [1, 1, 2] = false := by decide

-- A single point has a zero-length tour. Two representations of it are not two points.
example : accepts [((2, 2), (0, 0))] 1 [0] [0] = true := by decide
example : accepts [((2, 2), (0, 0))] 0 [0] [0] = false := by decide
example : accepts [((2, 2), (0, 0)), ((0, 0), (0, 0))] 1 [0, 1] [0, 0] = false := by decide
example : accepts [] 1 [] [] = false := by decide
example : verify ([true], bitEncode (([] : List ℕ), ([] : List ℕ))) = false := by decide
example : verify (bitEncode (diagonal, 4), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman
