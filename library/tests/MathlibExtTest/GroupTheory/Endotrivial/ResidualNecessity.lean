/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ResidualNecessity

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

-- Any element in the limit acts trivially under a split normalizer line.
example {G k : Type} [Group G] [Finite G] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (S : Sylow p G) (hs : (S : Subgroup G) ≠ ⊥)
    (χ : Subgroup.normalizer ((S : Subgroup G) : Set G) →* kˣ) (M : Rep.{0} k G)
    (P : Rep.{0} k (Subgroup.normalizer ((S : Subgroup G) : Set G)))
    (hp : CategoryTheory.Projective P)
    (e : Rep.res (Subgroup.normalizer ((S : Subgroup G) : Set G)).subtype M ≅
      CategoryTheory.Limits.biprod (characterRep χ) P)
    (a : Subgroup.normalizer ((S : Subgroup G) : Set G))
    (ha : (a : G) ∈ rhoInfty p (S : Subgroup G)) : χ a = 1 := by
  obtain ⟨b, hb, he⟩ := necessary S.isPGroup hs χ M ⟨P, hp, ⟨e⟩⟩ ha
  exact (congrArg χ (Subtype.ext he : b = a)).symm.trans (MonoidHom.mem_ker.mp hb)

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
