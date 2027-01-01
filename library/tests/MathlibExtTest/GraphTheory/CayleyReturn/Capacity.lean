/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Capacity

open MathlibExt.GraphTheory.CayleyReturn MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33

example {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k)
    (hk : 0 < k) (n : ℕ) : 0 ≤ 2 * k * (1 - avg Γ.gen (hit Γ n) 1) :=
  (energy_nonneg _ ∅ _).trans (hit_energy Γ hk n ∅)
