/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness
import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Emitter
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-! # Planar multiway cut: the reduction and its boundary cases -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar

open ArrayCut MetaMathlibExt.BitstringEncoding
open MultiwayCut (MultiwayCutFeasible)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec multiwayCutPlanarDec :=
  satDec_polyManyOneRed_multiwayCutPlanar

-- An unterminated dense input decodes to the empty conjunction, unlike a single empty clause.
example : bitDecode (emit (padDense [true])) = some trivialCut :=
  bitDecode_bitEncode trivialCut

example : ¬ (WellFormed (Board.mk 1 1 [false, false]).output ∧
    MultiwayCutFeasible (Board.mk 1 1 [false, false]).output) := by
  intro h
  have hw := (Board.correct (Board.mk 1 1 [false, false]) (by decide) (by decide)).mp h
  obtain ⟨a, ha⟩ := (wired_iff (φ := [[]]) (n := 1) (by decide) (by simp)).mp hw
  exact Cslib.Complexity.DenseSAT.clauseSat_nil a (ha [] (by simp))

example : WellFormed (Board.mk 1 1 (paddedBits 1 [[some true]])).output ∧
    MultiwayCutFeasible (Board.mk 1 1 (paddedBits 1 [[some true]])).output := by
  apply (Board.correct (Board.mk 1 1 (paddedBits 1 [[some true]])) (by decide) (by decide)).mpr
  apply (wired_iff (φ := [[some true]]) (n := 1) (by decide) (by simp)).mpr
  refine ⟨[true], fun c hc => ?_⟩
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨0, true, rfl, rfl⟩

-- Equal endpoints still need distinct middle vertices for separate occurrences.
example : subdivide 2 2 1 [(0, 1), (0, 1)] =
    (4, [(0, 2), (1, 2), (0, 3), (1, 3)], [0, 1], 1) := by decide

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar
