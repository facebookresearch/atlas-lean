/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Containers

/-! # Point stars and the overlap bound for distinct surface sections -/

namespace MathlibExt.Geometry.MotionIncidences

example (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    {L : Line | x ∈ L.val} ∈ pointSets := ⟨x, hx, rfl⟩

example {U W : Set Line} (hu : U ∈ surfaces) (hw : W ∈ surfaces)
    (T : Finset Line) (h : 5 ≤ T.card) (ht : ∀ L ∈ T, L ∈ U ∧ L ∈ W) : U = W := by
  by_contra hn
  have := surfaces_overlap U hu W hw hn T ht
  omega

end MathlibExt.Geometry.MotionIncidences
