/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Barrier

namespace MathlibExt.Geometry.SteinerRatio

example (o d e : Plane) : Alternating (fun hit q =>
    if hit then ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = o + s • d else q = o + d) o d e := by
  refine .step (t := 1) (by norm_num) (fun s hs ht => ⟨s, hs, ht, rfl⟩) (.terminal ?_)
  simp

example (f : Frame) (o : Plane) : Offers f o (fun _ q => q = o) :=
  offers_of_walks f rfl fun _ => .terminal rfl

end MathlibExt.Geometry.SteinerRatio
