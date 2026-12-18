/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackDefs

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
  (CliqueUnitThreeTrackInstance Graph CliqueUnitThreeTrackFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CliqueUnitThreeTrackInstance) :
    cliqueUnitThreeCircularTrackDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueUnitThreeTrackFeasible i := by
  simp [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode]

/-- One vertex, with unit arcs at `0` on circles of circumference `1`, is a clique of size
`1`. -/
example :
    cliqueUnitThreeCircularTrackDec
        (bitEncode ((1, [], 1) : CliqueUnitThreeTrackInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, ⟨fun _ => 1, fun _ _ => 0, fun _ => one_pos,
    fun u v h => absurd (Subsingleton.elim u v) h⟩, by decide, by decide⟩, Finset.univ, by simp,
    by simp⟩

/-- A clique size above the number of vertices is malformed. -/
example :
    cliqueUnitThreeCircularTrackDec
        (bitEncode ((1, [], 2) : CliqueUnitThreeTrackInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : CliqueUnitThreeTrackInstance) :=
    fun h => absurd h.2.2.2 (by decide)
  simp [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : cliqueUnitThreeCircularTrackDec [true] = false := by
  have h : bitDecode (α := CliqueUnitThreeTrackInstance) [true] = none := rfl
  simp [cliqueUnitThreeCircularTrackDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
