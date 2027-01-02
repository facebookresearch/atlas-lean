/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Sullivan, Conjecture 6.7.
Sullivan, arXiv:math/0605646v1, uses finite simple digraphs and exact-distance neighborhoods.
-/
module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.SullivanMinimumNeighborhoodWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-COMBINATORICS-0172`), CC BY 4.0. -/

/-- Sullivan's minimum-neighborhood conjecture: every finite nonempty simple digraph without
loops or digons has a vertex whose first and exact second out-neighborhoods together have size at
least twice the smaller of its first in- and out-neighborhoods. -/
noncomputable def conjecture : Prop :=
  ∀ (V : Type*) [Finite V] [Nonempty V] (G : Digraph V),
    Digraph.SecondNeighborhood.IsOriented G →
      ∃ v : V, 2 * min ({w : V | G.Adj w v}).ncard
        (Digraph.SecondNeighborhood.outNeighborhood G v).ncard ≤
        (Digraph.SecondNeighborhood.secondOutNeighborhood G v).ncard +
          (Digraph.SecondNeighborhood.outNeighborhood G v).ncard

/--
`conjecture` in full, as a statement: every finite nonempty oriented digraph has a vertex `v` with
`2 * min |N⁻(v)| |N⁺(v)| ≤ |N⁺⁺(v)| + |N⁺(v)|`, where `N⁻(v)` and `N⁺(v)` are the in- and
out-neighborhoods of `v` and `N⁺⁺(v)` is its exact second out-neighborhood.

Sullivan's AIM workshop summary (2006, arXiv:math/0605646v1, §6.1.3, "Other Conjectures Inspired by
(or related to) Conjecture 6.1"; unrefereed) states it as Conjecture 6.7. OpenAI's manuscript "A
proof of Seymour's second-neighborhood conjecture" (23 September 2026, released in the openai/math
repository, unrefereed) writes in its abstract: "This resolves Seymour's second neighborhood
conjecture positively." The preprint of Bourneuf, Charbit, Coulomb and Thomassé (arXiv:2611.32872,
November 2026, unrefereed) writes in its abstract: "We give a short alternative proof of Seymour's
Second Neighborhood Conjecture, recently proved by OpenAI."

Source: B. D. Sullivan, A summary of problems and results related to the Caccetta–Häggkvist
conjecture, arXiv:math/0605646v1 (2006), §6.1.3, Conjecture 6.7; OpenAI, A proof of Seymour's
second-neighborhood conjecture (manuscript, 23 September 2026), abstract, openai/math commit
231fff3d84,
https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf;
R. Bourneuf, P. Charbit, S. Coulomb and S. Thomassé, A short proof of Seymour's Second Neighborhood
Conjecture, arXiv:2611.32872 (2026), abstract.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 231fff3d), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.SullivanMinimumNeighborhoodWanted
