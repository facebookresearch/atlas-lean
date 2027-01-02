/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PhyloNetworkTwoLineages

/-!
# Two lineages at one reticulation: tests

The theorem for the single reticulation of a phylogenetic network, and two of its consequences:
with inheritance probability `1/2` every routing of the two lineages has probability `1/4`, and the
two routings that split the lineages between the parents have total probability `2 γ (1 - γ)`.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PhyloNetworkTwoLineages

open MathlibExt.Biology.PopulationGenetics.Coalescent

variable {V : Type*} [Fintype V] (N : PhyloNetwork V) {v p q : V}

-- The theorem, for the single reticulation `v` with parents `p ≠ q`.
example (hv : N.IsReticulation v) (hs : ∀ w, N.IsReticulation w → w = v) (hp : p ∈ N.parents v)
    (hq : q ∈ N.parents v) (hpq : p ≠ q) :
    N.routeProb v ![p, q] = N.inherit v p * (1 - N.inherit v p) :=
  (N.routeProb_two_lineages hv hs hp hq hpq).2.1

-- With inheritance probability `1/2`, both lineages go to `q` with probability `1/4`, and so do
-- the three other routings.
example (hv : N.IsReticulation v) (hs : ∀ w, N.IsReticulation w → w = v) (hp : p ∈ N.parents v)
    (hq : q ∈ N.parents v) (hpq : p ≠ q) (hγ : N.inherit v p = 1 / 2) :
    N.routeProb v ![p, p] = 1 / 4 ∧ N.routeProb v ![p, q] = 1 / 4 ∧
      N.routeProb v ![q, p] = 1 / 4 ∧ N.routeProb v ![q, q] = 1 / 4 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := N.routeProb_two_lineages hv hs hp hq hpq
  rw [h1, h2, h3, h4, hγ]
  norm_num

-- The two lineages split between the parents with probability `2 γ (1 - γ)`.
example (hv : N.IsReticulation v) (hs : ∀ w, N.IsReticulation w → w = v) (hp : p ∈ N.parents v)
    (hq : q ∈ N.parents v) (hpq : p ≠ q) :
    N.routeProb v ![p, q] + N.routeProb v ![q, p] =
      2 * N.inherit v p * (1 - N.inherit v p) := by
  obtain ⟨-, h2, h3, -, -⟩ := N.routeProb_two_lineages hv hs hp hq hpq
  rw [h2, h3]
  ring

end DomainsTest.Biology.PopulationGenetics.Coalescent.PhyloNetworkTwoLineages
