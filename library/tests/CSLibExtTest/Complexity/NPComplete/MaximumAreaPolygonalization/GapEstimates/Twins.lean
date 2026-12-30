/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Twins

/-!
# Twins at three ports of the origin
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates

example (b : ℕ) (hb : 1000 ≤ b) (i j k : Bool) :
    let port (s : ℤ) : Mark := ⟨(0, 0), ⟨s, (0, 0), (0, 0), 1⟩⟩
    scale b ^ 999 ≤ |tri (twin b (port 0) i) (twin b (port 1) j) (twin b (port 2) k)| := by
  intro port
  have small (s : ℤ) (hs : 0 ≤ s) (ht : s ≤ 2) : Small b (port s) := by
    have hn := scale_ge hb
    simp only [Small, port, Box, abs_zero, abs_one]
    exact ⟨⟨by positivity, by positivity⟩, ⟨by omega, by omega⟩,
      ⟨by positivity, by positivity⟩, hs, ht, trivial⟩
  apply triple hb (small 0 (by decide) (by decide)) (small 1 (by decide) (by decide))
    (small 2 (by decide) (by decide)) _ _ _ i j k <;> norm_num [port, tag, index]

example : tilt 2 ⟨1, (0, -3), (0, 0), -1⟩ = (341, 0) := by decide

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates
