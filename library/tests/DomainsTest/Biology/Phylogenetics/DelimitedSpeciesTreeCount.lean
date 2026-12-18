/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.DelimitedSpeciesTreeCount

/-! # Tests for the number of delimited species trees -/

namespace DomainsTest.Biology.DelimitedSpeciesTreeCount

open WantedExt.Biology.DelimitedSpeciesTreeCountWanted

-- Three samples: one single block, three two-block splits, one three-block
-- partition with three trees: `1 + 3 + 3 = 7` delimited species trees.
example : Nat.card (DelimitedSpeciesTree ({0, 1, 2} : Finset ℕ)) = 7 := by
  rw [(nat_card_delimitedSpeciesTree _ (by decide)).1]
  decide

-- Four samples: `1 + 7 + 6 * 3 + 15 = 41` delimited species trees.
example : Nat.card (DelimitedSpeciesTree (Finset.range 4)) = 41 := by
  rw [(nat_card_delimitedSpeciesTree _ (by decide)).1]
  decide

-- Four samples split into two unordered nonempty species: seven ways.
example : Nat.card {P : Finpartition ({0, 1, 2, 3} : Finset ℕ) //
    P.parts.card = 2} = 7 := by
  rw [(nat_card_delimitedSpeciesTree _ (by decide)).2.1]
  decide

-- The two-species closed form at five samples: `2 ^ 4 - 1 = 15`.
example : Nat.stirlingSecond 5 2 = 15 := by
  have h := (nat_card_delimitedSpeciesTree (Finset.range 5) (by decide)).2.2
  rw [Finset.card_range] at h
  rw [h]
  decide

end DomainsTest.Biology.DelimitedSpeciesTreeCount
