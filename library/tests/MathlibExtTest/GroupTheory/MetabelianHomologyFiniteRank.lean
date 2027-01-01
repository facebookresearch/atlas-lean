/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianHomologyFiniteRank

open MathlibExt.GroupTheory.MetabelianHomologyFiniteRankKourovka10Problem37Wanted

-- The bound is uniform over the subgroups and controls generators in the ambient group.
example (G : Type) [Group G] (hG : Group.FG G) (hA : Subgroup.derivedSeries G 2 = ⊥)
    (hH : ∀ n : ℕ, Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) n)) :
    ∃ r : ℕ, ∀ H : Subgroup G, H.FG →
      ∃ S : Finset G, S.card ≤ r ∧ Subgroup.closure (S : Set G) = H :=
  metabelianHomologyFiniteRank_holds G hG hA hH
