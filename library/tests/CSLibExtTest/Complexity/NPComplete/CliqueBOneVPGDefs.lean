/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueBOneVPGDefs

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CliqueBOneVPGInstance) :
    cliqueBOneVPGDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueBOneVPGFeasible i := by
  simp [cliqueBOneVPGDec, bitDecode_bitEncode]

/-- A single grid point is a bend path. -/
private theorem isBendPath_point : IsBendPath ((0, 0), (0, 0), (0, 0)) := by
  unfold IsBendPath; decide

/-- One vertex, represented by a single point, is a clique of size `1`. -/
example :
    cliqueBOneVPGDec (bitEncode ((1, [], 1) : CliqueBOneVPGInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, fun _ => ((0, 0), (0, 0), (0, 0)),
    fun _ => isBendPath_point, fun u v _ => Subsingleton.elim u v,
    fun u v h => absurd (Subsingleton.elim u v) h⟩, Finset.univ, by simp, by simp⟩

/-- A path whose legs are both oblique is not a bend path. -/
example : ¬ IsBendPath ((0, 0), (1, 1), (2, 2)) := by
  unfold IsBendPath; decide

/-- A clique size above the number of vertices is malformed. -/
example :
    cliqueBOneVPGDec (bitEncode ((1, [], 2) : CliqueBOneVPGInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : CliqueBOneVPGInstance) :=
    fun h => absurd h.2.2.1 (by decide)
  simp [cliqueBOneVPGDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : cliqueBOneVPGDec [true] = false := by
  have h : bitDecode (α := CliqueBOneVPGInstance) [true] = none := rfl
  simp [cliqueBOneVPGDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
