/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ResidualFlags

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

variable {G k : Type} [Group G] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

-- All p-subgroups of the normalizer lie in the limit, in particular S itself.
example (S : Sylow p G) : (S : Subgroup G) ≤ rhoInfty p (S : Subgroup G) :=
  (rho_limit p (S : Subgroup G) (S : Subgroup G)).2.2 (S : Subgroup G)
    Subgroup.le_normalizer S.isPGroup

-- A global character restricts to one annihilating the full filtration.
example [Finite G] (f : G →* kˣ) (S : Subgroup G) (hs : S ≠ ⊥) :
    rhoInfty p S ≤ (f.comp (Subgroup.normalizer (S : Set G)).subtype).ker.map
      (Subgroup.normalizer (S : Set G)).subtype :=
  transport_kills_rho hs f (fun _ _ _ g h _ _ => map_mul f h g) _ (fun _ => rfl)

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
