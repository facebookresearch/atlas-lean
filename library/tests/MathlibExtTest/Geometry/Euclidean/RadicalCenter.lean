/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.RadicalCenter

/-! # Tests for the three configurations of radical axes -/

open EuclideanGeometry EuclideanGeometry.Sphere

namespace MathlibExtTest.Geometry.Euclidean.RadicalCenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (hdim : Module.finrank ℝ E = 2) (s t u : Sphere E)
  (hst : s.center ≠ t.center) (htu : t.center ≠ u.center) (hus : u.center ≠ s.center)
  (hs : 0 < s.radius) (ht : 0 < t.radius) (hu : 0 < u.radius)

include hdim hst htu hus hs ht hu

-- Two power equations determine the point when the centers are noncollinear.
example (hc : ¬ Collinear ℝ {s.center, t.center, u.center}) :
    ∃! x : E, s.power x = t.power x ∧ t.power x = u.power x := by
  obtain ⟨x, ⟨h₁, h₂, _⟩, huniq⟩ := (radicalCenter hdim s t u hst htu hus hs ht hu).1 hc
  refine ⟨x, ⟨(mem_radicalAxis_iff hst x).mp h₁, (mem_radicalAxis_iff htu x).mp h₂⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  exact huniq y ⟨(mem_radicalAxis_iff hst y).mpr hy, (mem_radicalAxis_iff htu y).mpr hy',
    (mem_radicalAxis_iff hus y).mpr (hy.trans hy').symm⟩

-- For collinear centers a common point on the three circles forces coincident axes.
example (hc : Collinear ℝ {s.center, t.center, u.center}) {x : E}
    (hxs : x ∈ s) (hxt : x ∈ t) (hxu : x ∈ u) :
    (radicalAxis s t : Set E) = radicalAxis u s := by
  rcases (radicalCenter hdim s t u hst htu hus hs ht hu).2 hc with h | h
  · exact (Set.disjoint_left.mp h.1 (mem_radicalAxis_of_mem hst hxs hxt)
      (mem_radicalAxis_of_mem htu hxt hxu)).elim
  · exact h.1.trans h.2

-- Unequal power at a point of the first axis rules out the coincident case.
example (hc : Collinear ℝ {s.center, t.center, u.center}) {x : E}
    (hx : x ∈ radicalAxis s t) (hne : t.power x ≠ u.power x) :
    Disjoint (radicalAxis t u : Set E) (radicalAxis u s) := by
  rcases (radicalCenter hdim s t u hst htu hus hs ht hu).2 hc with h | h
  · exact h.2.1
  · have hx' : x ∈ (radicalAxis t u : Set E) := by
      rw [← h.1]
      exact hx
    exact (hne ((mem_radicalAxis_iff htu x).mp hx')).elim

end MathlibExtTest.Geometry.Euclidean.RadicalCenter
