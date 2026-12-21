/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Lift
import Mathlib.Tactic.NormNum

/-! Identical endpoints give exactly their singleton, not a whole-circle arc. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsLift

example : (Arc.span 0 0).region = {((0 : ℝ) : AddCircle (1 : ℝ))} := by
  rw [span_region_image 0 0 (by norm_num) (by norm_num)]; simp
example : (Arc.span (3/4) (1/4)).region = (fun x : ℝ => (x : AddCircle (1:ℝ))) ''
    Set.Icc (3/4 : ℝ) (5/4) := by
  rw [span_region_image _ _ (by norm_num) (by norm_num)]; norm_num

-- One is not a canonical coordinate. The unchecked point span (1,1) has empty region,
-- not the singleton representing the seam point.
example : (Arc.span 1 1).region = ∅ := by
  ext z
  constructor
  · rintro ⟨p, hp, lo, _⟩
    have eq : p = (1, 1) := by simpa [Arc.pieces, Arc.seam, Arc.start, Arc.stop] using hp
    subst p
    have hi := (AddCircle.equivIco (1 : ℝ) 0 z).property.2
    norm_num at lo hi
    exact (not_lt_of_ge lo hi).elim
  · intro no
    exact no.elim

end Cslib.Algorithms.Lean.CircularCover.TestsLift
