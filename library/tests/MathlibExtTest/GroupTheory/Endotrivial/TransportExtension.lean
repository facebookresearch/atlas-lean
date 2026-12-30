/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.TransportExtension

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

-- Check both directions with an ordinary import and the ambient kernel.
example {G k : Type} [Group G] [Finite G] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (S : Sylow p G) (hs : (S : Subgroup G) ≠ ⊥)
    (χ : Subgroup.normalizer ((S : Subgroup G) : Set G) →* kˣ) :
    rhoInfty p (S : Subgroup G) ≤
        χ.ker.map (Subgroup.normalizer ((S : Subgroup G) : Set G)).subtype ↔
      ∃ w : G → kˣ, Endotrivial.TransportLaw S 1 w ∧
        ∀ n : Subgroup.normalizer ((S : Subgroup G) : Set G), w n = χ n := by
  constructor
  · intro hk
    obtain ⟨w, _, hw, hn⟩ := exists_transport S hs χ hk
    exact ⟨w, hw, hn⟩
  · rintro ⟨w, hw, hn⟩
    exact transport_kills_rho hs w hw χ hn

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
