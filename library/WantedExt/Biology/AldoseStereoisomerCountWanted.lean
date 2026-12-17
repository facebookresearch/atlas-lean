/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

namespace WantedExt.Biology.AldoseStereoisomerCount

/-- The open-chain aldoses with `k + 3` carbons, for `k : Fin 4`, are the aldotrioses,
aldotetroses, aldopentoses, and aldohexoses. In a standard Fischer projection, carbon
positions are indexed from zero, with the aldehyde at the top and the terminal `CH₂OH` at
the bottom. The chirality centres are exactly the internal carbons. A stereoisomer is
specified by the side of each internal hydroxyl group (`true` for right, `false` for left;
hydrogen is on the other side). At the centre farthest from the aldehyde, right is the R
configuration of D-glyceraldehyde, making the sugar D; left makes it L. A D,L pair has D
first and L second, with opposite configurations at every centre.

There are `k + 1` chirality centres, `2 ^ (k + 1)` stereoisomers, and `2 ^ k` D,L pairs,
giving respectively `(1, 2, 1)`, `(2, 4, 2)`, `(3, 8, 4)`, and `(4, 16, 8)`. Each D sugar
and each L sugar has exactly one partner in these pairs. Ketoses and cyclic forms are
excluded.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), §25.3, “D, L Sugars”,
https://openstax.org/books/organic-chemistry/pages/25-3-d-l-sugars, and §25.4,
“Configurations of the Aldoses”, Fig. 25.4 and the Fischer projection construction,
https://openstax.org/books/organic-chemistry/pages/25-4-configurations-of-the-aldoses. -/
public theorem_wanted aldose_stereoisomer_counts (k : Fin 4) :
    let Centre := {i : Fin (k.val + 3) // 0 < i.val ∧ i.val < k.val + 2}
    let Configuration := Centre → Bool
    let farthest : Centre :=
      ⟨⟨k.val + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩,
        Nat.zero_lt_succ _, Nat.lt_succ_self _⟩
    let IsPair : Configuration × Configuration → Prop := fun (d, l) =>
      d farthest = true ∧ l farthest = false ∧ ∀ i, l i = !(d i)
    Fintype.card Centre = k.val + 1 ∧
      Fintype.card Configuration = 2 ^ (k.val + 1) ∧
      Fintype.card {p // IsPair p} = 2 ^ k.val ∧
      (∀ d, d farthest = true → ∃! l, IsPair (d, l)) ∧
      (∀ l, l farthest = false → ∃! d, IsPair (d, l))

end WantedExt.Biology.AldoseStereoisomerCount
