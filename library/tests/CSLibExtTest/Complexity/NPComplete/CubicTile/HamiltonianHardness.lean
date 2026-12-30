/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.HamiltonianHardness

open MetaMathlibExt.Complexity.NPComplete.CubicTile
open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicHamiltonianPlanar
open Cslib.Complexity.DenseSAT

-- An empty formula is accepted.
example : independentSetCubicHamiltonianPlanarDec (denseMap []) = true := by
  rw [← denseMap_correct]
  simp [denseSatDec, SAT, cnfSat, decodeCNF, decodeAux]

-- A completed empty clause is rejected.
example : independentSetCubicHamiltonianPlanarDec (denseMap [false, false]) = false := by
  rw [← denseMap_correct]
  simp [denseSatDec, SAT, cnfSat, clauseSat, decodeCNF, decodeAux]

-- The source here is SAT with binary indices.
example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec independentSetCubicHamiltonianPlanarDec :=
  satDec_polyManyOneRed_independentSetCubicHamiltonianPlanar
