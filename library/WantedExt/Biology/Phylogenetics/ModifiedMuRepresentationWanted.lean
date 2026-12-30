/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ModifiedMuRepresentation

/-!
# The modified μ-representation encodes semi-binary stack-free orchard networks

Reichling, van Iersel and Murakami show that the modified μ-representation (in-degree followed
by path counts to the leaves, for every node) determines a semi-binary stack-free orchard network
up to isomorphism among semi-binary stack-free networks on the same taxa, so that the μ*-distance
is a metric on semi-binary stack-free orchard networks. The statement is
`semiBinary_stackFree_orchard_muStar_encoding`. The networks are planted, as in
`Domains.Biology.Phylogenetics.OrchardNetworks`; the network of the source is the part below the
planted root, and `Domains.Biology.Phylogenetics.ModifiedMuRepresentation` reads every notion on
that part.

## References

* C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary phylogenetic
  networks using μ-representations*, Advances in Applied Mathematics 172 (2026), 102953
  (Theorem 1, Section 3.3), https://doi.org/10.1016/j.aam.2025.102953.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ModifiedMuRepresentationWanted

open WantedExt.Biology.OrchardNetworksWanted Phylogenetics.ModifiedMuRepresentation

/-- **μ* encoding of semi-binary stack-free orchard networks.** Networks are planted networks on
finite vertex types (`IsNetwork`: a root of indegree 0 and outdegree 1, tree nodes, reticulations
of outdegree 1, and leaves bijectively labelled by the taxa); the network of the source is the
part below the planted root, on which the modified μ-representation, the μ*-distance,
isomorphism and semi-binarity are read (`Phylogenetics.ModifiedMuRepresentation`). Orchard
networks are those of `IsOrchard`. The following hold.

1. If `N₁` is an orchard network that is semi-binary and stack-free, and `N₂` is a network that
   is semi-binary and stack-free, with the same taxa as `N₁`, then `N₁` and `N₂` have the same
   modified μ-representation if and only if they are isomorphic.
2. Consequently, for semi-binary stack-free orchard networks `N₁` and `N₂` on the same taxa, the
   μ*-distance between them is `0` if and only if they are isomorphic.
3. For any `N₁` and `N₂`, the μ*-distance is symmetric.
4. For any `N₁`, `N₂` and `N₃`, the μ*-distance satisfies the triangle inequality.

Parts 2–4 say that the μ*-distance is a metric on semi-binary stack-free orchard networks on a
given set of taxa, up to isomorphism; parts 3 and 4 need no hypothesis.

Source: C. Reichling, L. van Iersel and Y. Murakami, *Metrics for classes of semi-binary
phylogenetic networks using μ-representations*, Advances in Applied Mathematics 172 (2026),
102953 (Theorem 1, Section 3.3), https://doi.org/10.1016/j.aam.2025.102953. -/
theorem_wanted semiBinary_stackFree_orchard_muStar_encoding
    {V₁ V₂ V₃ X : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] :
    (∀ (N₁ : NetworkData V₁ X) (N₂ : NetworkData V₂ X),
      IsOrchard N₁ → IsSemiBinary N₁ → IsStackFree N₁ →
      IsNetwork N₂ → IsSemiBinary N₂ → IsStackFree N₂ → N₁.taxa = N₂.taxa →
      (muStarRepresentation N₁ = muStarRepresentation N₂ ↔ Isomorphic N₁ N₂)) ∧
    (∀ (N₁ : NetworkData V₁ X) (N₂ : NetworkData V₂ X),
      IsOrchard N₁ → IsSemiBinary N₁ → IsStackFree N₁ →
      IsOrchard N₂ → IsSemiBinary N₂ → IsStackFree N₂ → N₁.taxa = N₂.taxa →
      (muStarDistance N₁ N₂ = 0 ↔ Isomorphic N₁ N₂)) ∧
    (∀ (N₁ : NetworkData V₁ X) (N₂ : NetworkData V₂ X),
      muStarDistance N₁ N₂ = muStarDistance N₂ N₁) ∧
    (∀ (N₁ : NetworkData V₁ X) (N₂ : NetworkData V₂ X) (N₃ : NetworkData V₃ X),
      muStarDistance N₁ N₃ ≤ muStarDistance N₁ N₂ + muStarDistance N₂ N₃)

end WantedExt.Biology.Phylogenetics.ModifiedMuRepresentationWanted
