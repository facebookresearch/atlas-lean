/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.HexagonalMeshCertificate

/-! # The central cell, an interior joint, and a boundary anchor -/

open WantedExt.Biology.HexagonalSpringNetworkWanted Mesh

example : face 18 = node 0 := rfl

example : ¬ outer (node 2 5) ∧ outer (node 4 5) := by
  simp only [outer_iff]
  decide

example : Disjoint (inside (corners 18)) (inside (corners 0)) := separate _ _ (by decide)

example (x : Plane) (hx : x ∈ square 252) : ∃ c, x ∈ closure (inside (corners c)) := by
  rwa [← cover, Set.mem_iUnion] at hx
