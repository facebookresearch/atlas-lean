/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.CondorcetDomainBounds

/-! # Clients of the Condorcet-domain bounds on a finite axis -/

namespace MathlibExtTest.GameTheory.SocialChoice.CondorcetDomainBounds

open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice

example : Finite (StrictTotalOrder (Fin 4)) := inferInstance

-- Appending a last-ranked endpoint and deleting it recovers the original ballot.
example (s : StrictTotalOrder (Fin 3)) :
    IsRankedLast (extendLast s (0 : Fin 4)) 0 ∧ restrictSuccAbove (extendLast s 0) 0 = s :=
  ⟨isRankedLast_extendLast s _, restrictSuccAbove_extendLast s _⟩

example : Nat.card (SinglePeakedOrders 4) = 8 := card_singlePeakedOrders 3

example (r s : StrictTotalOrder ℕ) : IsCondorcetDomain ({r, s} : Set (StrictTotalOrder ℕ)) :=
  isCondorcetDomain_pair r s

-- On any axis with a cyclic triple of ballots, enlarging the electorate is not needed:
-- these three orders already prevent the universal set from being a Condorcet domain.
example {r s t : StrictTotalOrder (Fin 4)} (hr : r.lt 0 1 ∧ r.lt 1 2)
    (hs : s.lt 1 2 ∧ s.lt 2 0) (ht : t.lt 2 0 ∧ t.lt 0 1) :
    ¬ IsCondorcetDomain (Set.univ : Set (StrictTotalOrder (Fin 4))) :=
  not_isCondorcetDomain_of_cyclic_triple (Set.mem_univ r) (Set.mem_univ s) (Set.mem_univ t)
    hr.1 hr.2 hs.1 hs.2 ht.1 ht.2

end MathlibExtTest.GameTheory.SocialChoice.CondorcetDomainBounds
