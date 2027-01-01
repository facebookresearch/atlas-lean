/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.SpringPolygonGeometry

/-! # Straight subdivisions and signed crossings -/

open WantedExt.Biology.HexagonalSpringNetworkWanted Mesh

example (a b x : Plane) : crossing x a b + crossing x b a = 0 := by
  rw [crossing_swap x b a, neg_add_cancel]

example (p : Fin 6 → Plane) (hp : Supported p) (i : Fin 6) :
    p i ∈ frontier (inside p) := by
  rw [hp.polygon.2.2.2]
  exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
