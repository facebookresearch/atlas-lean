/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.WestLead.Clearance

/-!
# Clearance at the first pin, a lower pin, and the neighboring column
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Streets Tiles

-- Read the first pin's lead backwards from the vertex next to the old marker.
example : Disjoint (trace ((0, 0), (20000, 0))) (trace ((9000, 1000), (9000, 2000))) := by
  refine west_lead_disjoint (m := 1) (k := 1) (x := 10000)
    (l := {⟨⟨(85, 0), .south⟩, .last .pin⟩}) (by decide) (by simp [district]) ?_
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, Multiset.mem_singleton_self _, (1500, -1000), (500, -1000),
    by decide +kernel, rfl, rfl⟩

-- The same horizontal run as the original marker-to-exit segment, one cell lower.
example : Disjoint (trace ((-1, 0), (20000, 0))) (trace ((9000, -2280000), (20000, -2280000))) := by
  refine west_lead_disjoint (m := 2) (k := 1) (x := 10000)
    (l := {⟨⟨(199, 0), .south⟩, .last .pin⟩}) (by decide) (by simp [district]) ?_
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, Multiset.mem_singleton_self _, (2500, -1000), (2500, 10000),
    by decide +kernel, rfl, rfl⟩

-- The boundary endpoint is directly below the exit. The segment crosses the axis farther east.
example : Disjoint (trace ((0, 0), (20000, 0))) (trace ((20000, -1000), (27263, 1542))) := by
  refine west_lead_disjoint (m := 1) (k := 1) (x := 10000)
    (l := {⟨⟨(85, 1), .east⟩, .first (.four 0)⟩}) (by decide) (by simp [district]) ?_
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, Multiset.mem_singleton_self _, (-10000, -3500), (-2737, -958),
    by decide +kernel, rfl, rfl⟩
