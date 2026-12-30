/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.LowerCenters

namespace MathlibExt.Geometry.Steinhaus

example {s S : Set ℂ} {v : ℂ} (hv : v ∉ supportField s) (h : Separated S) :
    Filter.Eventually (fun z => v + grid z ∉ supportField s ∧
      ∀ y ∈ S, y ∈ supportField s → y ∉ plane v 1 →
        (v + grid z - y) * starRingEnd ℂ (v + grid z - y) ∉ rationalGrid) gridFilter := by
  simpa using avoid_supportField (n := 1) (v := v) (s := s) h one_ne_zero (by simp)
    (fun he => hv he.1)

example {s : Set ℂ} {u : ℂ} (hu : u ∉ supportField s)
    (hn : u * starRingEnd ℂ u = 1) :
    Filter.Eventually (fun z => u * grid z ∉ supportField s) gridFilter := by
  have hs : Separated ∅ := by simp [Separated]
  have hu' : u ≠ 0 := fun he => by simp [he] at hn
  simpa using avoid_supportField (n := 1) (v := 0) (s := s) hs hu'
    (by simpa using hn) (fun he => hu he.2)

end MathlibExt.Geometry.Steinhaus
