/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetTwoSubdivisionPlanarHardness

/-!
# Tests for independent set on planar 2-subdivisions
-/

open MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoSubdivisionPlanar
open Cslib.Complexity Cslib.Complexity.DenseSAT

example : PolyManyOneRed Cslib.CookLevin.satDec independentSetTwoSubdivisionPlanarDec :=
  satDec_polyManyOneRed_independentSetTwoSubdivisionPlanar

-- An empty formula and a single empty clause give different answers.
example : emit [] = (1, [], 1) := by decide

example : independentSetTwoSubdivisionPlanarDec (reduceDense [false, false]) = false := by
  rw [← reduceDense_correct]
  simp [denseSatDec, SAT, decodeCNF, decodeAux, cnfSat, clauseSat]

-- One row, two sign columns. A positive occurrence removes the west attachment at slot 0.
example : (0, 6) ∉ edges 1 2 [true, false] ∧ (10, 16) ∈ edges 1 2 [true, false] := by decide

-- Subdividing the remaining 27 edges adds 54 vertices and raises the bound by 27.
example : let out := emit [true, false, true, false, true, false]
          out.1 = 74 ∧ out.2.1.length = 81 ∧ out.2.2 = 37 ∧
          out.2.1.take 3 = [(0, 20), (20, 21), (21, 1)] := by decide +kernel
