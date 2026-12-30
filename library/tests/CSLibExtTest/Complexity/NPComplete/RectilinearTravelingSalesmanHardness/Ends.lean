/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Ends

/-! # Closing a circuit and reinitializing the accumulator -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes

example : (start 2).Rel .logic [] [false, true, false] :=
  start_rel.mpr ⟨[true, false], rfl, rfl⟩

example : (reset 2).Rel .logic [true, false, true] [false, false, true] :=
  reset_rel.mpr ⟨[false, true], rfl, rfl, rfl⟩

example : ¬ (reset 1).Rel .logic [true, true] [false, false] := by simp [reset_rel]

example : ¬ (finish 2).Rel .logic [false, true, true] [] := by simp [finish_rel]

example : ¬ (reset 1).Rel .link [false, true] [true, false] := by
  intro h
  obtain ⟨a, b, v, _, ha, hb⟩ := reset_link h
  simp at ha hb
  grind
