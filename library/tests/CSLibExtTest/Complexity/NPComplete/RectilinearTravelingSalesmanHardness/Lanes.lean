/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Lanes

/-! # A literal pair used in the two directions of a sweep -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes

example : (pair (some false)).Rel .logic [false, false] [false, true] :=
  (logic_pair _).mpr ⟨_, _, rfl, rfl⟩

example : (pair (some true)).Rel .logic [true, false] [false, true] :=
  (logic_pair _).mpr ⟨_, _, rfl, rfl⟩

example (x y : Bool) : (pair none).Rel .logic [x, y] [y, x] := by
  apply (logic_pair _).mpr
  exact ⟨x, y, rfl, by simp [hit]⟩

example : ¬ (pair none).Rel .link [false, true] [true, false] := by simp [link_pair]

example : (straight.beside straight).outs = (pair none).ins := by decide +kernel

example : (straight.beside straight).h = (pair (some true)).h := by decide +kernel
