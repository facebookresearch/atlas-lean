/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Compact
import MathlibExt.GroupTheory.LinearGroupFreePair.Bounds

/-!
# Applying the cone criterion to one expanding matrix
-/

open Matrix MathlibExt.GroupTheory.LinearGroupFreePair

example {G K : Type} [Group G] [NormedField K] {n : ℕ} [NeZero n]
    {ρ : G →* Mat n K} (hs : Separates ρ) (hc : CompactSubfields K)
    (g : G) (hd : (ρ g).det = 1) {r : K} (hr : 1 < ‖r‖)
    {v : Fin n → K} (hv : v ≠ 0) (he : ρ g *ᵥ v = r • v) :
    ∃ g : Fin 2 → G, Function.Injective (FreeGroup.lift g) :=
  hs.free_pair (hc.expanding g one_ne_zero (by rwa [one_smul]) hr hv (by rwa [one_smul]))
