/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.PlaneExtension

namespace MathlibExt.Geometry.Steinhaus

example : ∃ x ∈ lattice 0 1, support x = planeSupport 0 1 ∧
    Separated {x} ∧ Prepared {x} (planeSupport 0 1) := by
  simpa using extend_plane (v := 0) (u := 1) (S := ∅) (by simp [Separated])
    (prepared_of_smaller (by simp)) (by simp) (by simp) (by simp) rfl (by simp)

example {x : ℂ} {s : Finset ℂ} (h : (support x).card < s.card) : Prepared {x} s := by
  apply prepared_of_smaller
  simpa using h

end MathlibExt.Geometry.Steinhaus
