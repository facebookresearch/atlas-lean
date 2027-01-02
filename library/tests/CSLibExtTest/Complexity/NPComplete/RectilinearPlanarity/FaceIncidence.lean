/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceIncidence

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def squareBoundary : List Step :=
  [⟨3, 0, 0, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 3⟩, ⟨2, 3, 3, 0⟩]

private theorem square_face : Face squareBoundary :=
  ⟨⟨(0, 3), by simp [Trace, Step.start, Step.finish, squareBoundary]⟩,
    by decide, Or.inl (by decide)⟩

private def clockwise : List Step :=
  [⟨2, 0, 1, 3⟩, ⟨1, 3, 0, 2⟩, ⟨0, 2, 3, 1⟩, ⟨3, 1, 2, 0⟩]

example : Disk {0, 1, 2, 3} {squareBoundary, clockwise} := by
  constructor
  · intro l hl
    change l ∈ squareBoundary ::ₘ ({clockwise} : Multiset _) at hl
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact square_face
    · exact ⟨⟨(0, 2), by simp [clockwise, Trace, Step.start, Step.finish]⟩,
        by decide, Or.inr ⟨by decide, by simp [clockwise, Step.turn, StatMech.Onsager.ons_turnPow]⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro c hc
    refine ⟨c 0, ?_⟩
    have h₀ := hc ⟨0, 0, 1⟩ (by decide)
    have h₁ := hc ⟨1, 1, 2⟩ (by decide)
    have h₂ := hc ⟨2, 2, 3⟩ (by decide)
    simp [h₀, h₁, h₂] at *
  · decide +kernel

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
