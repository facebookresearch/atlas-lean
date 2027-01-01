/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SatReduction

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open BitstringEncoding

example : rectilinearPlanarityDec (reduceBits []) = false := by
  rw [← reduceBits_eq]
  rfl

example : rectilinearPlanarityDec (reduceBits (bitEncode ((0, []) :
    MonotoneThreeSat.MonotoneThreeSatInstance))) = true := by
  rw [← reduceBits_eq]
  simp only [MonotoneThreeSat.monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [MonotoneThreeSat.WellFormed], [], rfl, by simp⟩

example : translate (1, [[(0,true),(0,false),(0,true)]]) = (0, [(0,0)]) := by
  simp [translate,MonotoneThreeSat.WellFormed]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
