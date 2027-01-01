/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.HitLimit

open MathlibExt.GraphTheory.CayleyReturn MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open Filter Topology

example {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k) (x : G)
    (hx : x ≠ 1) : Tendsto (fun n ↦ hit Γ n x - avg Γ.gen (hit Γ n) x) atTop (𝓝 0) := by
  simpa [hx] using hit_defect_tendsto Γ x
