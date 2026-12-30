/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.CarlsonThevenaz

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

-- The trivial normalizer character always lifts.
example (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] (s : Sylow p G) (hs : (s : Subgroup G) ≠ ⊥) :
    ∃ M : Rep.{0} k G, IsEndotrivial M ∧
      ∃ P : Rep.{0} k (N (s : Subgroup G)), CategoryTheory.Projective P ∧
        Nonempty (Rep.res (N (s : Subgroup G)).subtype M ≅
          CategoryTheory.Limits.biprod (characterRep (1 : N (s : Subgroup G) →* kˣ)) P) := by
  apply (carlsonThevenazConjecture_holds p G k s hs 1).mpr
  exact transport_kills_rho hs (fun _ => (1 : kˣ)) (fun _ _ _ _ _ _ _ => (one_mul _).symm)
    1 (fun _ => rfl)

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
