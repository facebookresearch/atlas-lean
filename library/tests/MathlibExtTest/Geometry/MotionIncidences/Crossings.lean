/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Crossings

/-! # Locations in the affine chart and the cutoff on a singleton -/

namespace MathlibExt.Geometry.MotionIncidences

example {S : Finset Line} {p : Line × Line} (hp : p ∈ edges S) :
    location p ≠ 0 :=
  affine_ne_zero (Cross.spec (p := p) (mem_pairs.mp hp).2.2.2.1).2

example (A : Line) : edges {A} = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨ha, hb, hn, _⟩ := mem_pairs.mp hp
  exact hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)

end MathlibExt.Geometry.MotionIncidences
