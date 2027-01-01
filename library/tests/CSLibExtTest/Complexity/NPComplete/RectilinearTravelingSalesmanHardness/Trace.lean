/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Trace

/-! # Computation and connectivity across one seam -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def upper : Patch := ⟨6, 6, [], [2], [], [⟨(2, 5), 2, .n⟩]⟩

private def lower : Patch :=
  ⟨6, 6, [2], [], [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 0, .n⟩], [⟨(2, 1), 1, .we⟩]⟩
private theorem top : upper.Valid := by constructor <;> decide +kernel

private theorem bottom : lower.Valid := by constructor <;> decide +kernel

open Patch

private theorem base : upper.Covered := by
  refine ⟨top, ?_⟩
  rintro v x y ⟨_, rfl, rfl⟩ b _ hy
  simpa [bits, upper] using hy

private theorem wire : lower.Covered := by
  refine ⟨bottom, ?_⟩
  rintro v x y ⟨hg, rfl, rfl⟩ b hx _ t ht
  obtain rfl := List.mem_singleton.mp ht
  exact (hg _ (List.mem_cons_self ..) 1 0).trans (hx _ (List.mem_singleton_self _))

example : (upper.stack lower).Rel .logic [] [] := by
  rw [rel_stack top bottom rfl]
  refine ⟨[false], ⟨fun _ => false, by simp [upper], rfl, rfl⟩, ?_⟩
  refine ⟨fun c => decide (c.2 = 1), ?_, rfl, rfl⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨1, rfl, by decide +kernel⟩
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨0, rfl, by decide +kernel⟩

example : (upper.beside lower).Covered := base.beside wire rfl
