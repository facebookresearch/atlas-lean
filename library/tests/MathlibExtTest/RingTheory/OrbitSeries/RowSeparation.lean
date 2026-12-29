/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.RowSeparation

open MathlibExt.OrbitSeries

variable {p n : ℕ} [Fact p.Prime] (W : Plane p n) (G : Subgroup (GL (Fin n) (ZMod p)))

-- With just one block, separate lifting is already global lifting.
example (h : ∀ g h : G, W.block g = W.block h) : W.splitSpan G = columnSpan G := by
  apply le_antisymm _ (W.le_splitSpan G)
  intro v hv
  obtain ⟨w, hw, he⟩ := hv (W.block (1 : G))
  rwa [show v = w from funext fun g => he g (h _ _)]
