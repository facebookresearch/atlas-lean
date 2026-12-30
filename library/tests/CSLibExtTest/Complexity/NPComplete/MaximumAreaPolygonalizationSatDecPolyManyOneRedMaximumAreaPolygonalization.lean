/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationSatDecPolyManyOneRedMaximumAreaPolygonalization
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Board

/-!
# The reduction and two one-cell images
-/

open MetaMathlibExt.Complexity.NPComplete
open MaximumAreaPolygonalization
open Layout Layout.Streets

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec maximumAreaPolygonalizationDec :=
  satDec_polyManyOneRed_maximumAreaPolygonalization

-- A negative unit clause can be satisfied by setting its variable to false.
example : maximumAreaPolygonalizationDec (emit table 1 1 [false, true]) = true := by
  refine (emit_iff 1 1 (by decide) (by decide) _).mpr ?_
  refine ⟨fun _ j => decide (0 < j), fun _ _ => false, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨rfl, rfl, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact (CubicTile.cell_iff _ _ _ _ _ _).mpr ⟨rfl, rfl⟩

-- An empty clause cannot turn the west input from false to true.
example : maximumAreaPolygonalizationDec (emit table 1 1 [false, false]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨u, v, h⟩ := (emit_iff 1 1 (by decide) (by decide) [false, false]).mp h
  obtain ⟨hw, he, hc⟩ := h 0 (by decide)
  have hx := ((CubicTile.cell_iff false false _ _ _ _).mp (hc 0 (by decide))).2
  simp [hw, he] at hx
