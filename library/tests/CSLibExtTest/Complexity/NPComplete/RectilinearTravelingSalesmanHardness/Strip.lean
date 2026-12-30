/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Strip

/-! # One active pair with pass-through lanes on either side -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes

example : columns true 4 = [2, 38, 74, 110] := by decide

example : (layer 1 1 (some true)).Rel .logic [false, false, true, false]
    [false, true, true, false] :=
  (layer_rel ..).mpr ⟨[false], [false], false, true, rfl, rfl, rfl, rfl, by simp⟩

example : (copies straight 0).Rel .link [] [] := (bank_rel 0).mpr ⟨rfl, rfl⟩

example : ¬ (copies straight 2).Rel .logic [true, false] [false, true] := by simp [bank_rel]

example : Regular ((layer 1 0 none).stack (layer 0 1 (some false))) 3 :=
  (layer_regular ..).stack (layer_regular ..)
