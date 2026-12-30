/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Chip

/-! # Truth tables, connectivity, and the reset boundary -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Chip

example (x y z : Bool) : nand.layout.Rel .logic [x, y] [z] ↔ z = !(x && y) := by
  cases x <;> cases y <;> simp [rel, rule]

example : ¬ nand.layout.Rel .link [true, false] [true] := by simp [rel, rule]

example : reset.layout.Rel .link [true] [false] := by simp [rel, rule]

example : ¬ reset.layout.Rel .logic [false] [false] := by simp [rel, rule]

example (x : Bool) :
    (fork.layout.stack nand.layout).Rel .logic [x] [!x] := by
  rw [Patch.rel_stack (covered fork).toValid (covered nand).toValid rfl]
  exact ⟨[x, x], by simp [rel, rule], by simp [rel, rule]⟩

example : (fork.layout.stack nand.layout).Covered := by
  apply (covered fork).stack (covered nand) rfl rfl
  intro x y z hf _ b hx _
  obtain ⟨a, rfl, rfl⟩ := (rel ..).mp hf
  simpa using hx
