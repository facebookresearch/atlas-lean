/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

set_option autoImplicit false

universe u

def IsQEInvariantVector {G E : Type u} [Group G] [NormedAddCommGroup E] [Module ℂ E]
    (π : Representation ℂ G E) (Q : Set G) (ε : ℝ) (ξ : E) : Prop :=
  ξ ≠ 0 ∧ ∀ g ∈ Q, ‖π g ξ - ξ‖ < ε * ‖ξ‖

def AlmostHasInvariantVectors {G E : Type u} [TopologicalSpace G] [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∀ (Q : Set G) (ε : ℝ), IsCompact Q → 0 < ε → ∃ ξ : E, IsQEInvariantVector π Q ε ξ

def HasNonzeroInvariantVector {G E : Type u} [Group G]
    [NormedAddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) : Prop :=
  ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ ∀ g : G, π g ξ₀ = ξ₀

def IsKazhdanPair {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (Q : Set G) (ε : ℝ) : Prop :=
  IsCompact Q ∧ 0 < ε ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : Representation ℂ G E),
      (∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖) →
      (∀ ξ : E, Continuous fun g => π g ξ) →
      (∃ ξ : E, IsQEInvariantVector π Q ε ξ) →
      HasNonzeroInvariantVector π

/-- **Kazhdan's property (T) for locally compact groups.** Let $G$ be a locally compact Hausdorff
topological group. For a compact subset $Q \subseteq G$ and $\varepsilon > 0$, a vector $\xi$ of a
strongly continuous unitary representation $(\pi, \mathcal{H})$ of $G$ on a complex Hilbert space
$\mathcal{H}$ is $(Q, \varepsilon)$-invariant if
$\sup_{g \in Q} \|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$, and $(Q, \varepsilon)$ is a Kazhdan pair
for $G$ if every such representation admitting a $(Q, \varepsilon)$-invariant vector admits a
nonzero invariant vector. Then $G$ has Kazhdan's property (T) if $G$ admits a Kazhdan pair
$(Q, \varepsilon)$. Two characterisations of this property are stated on the page *Characterisations
of Kazhdan's property (T) for locally compact groups*.

Source: Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press, 2008, Chapter 1, §1.1, Definitions 1.1.1 and 1.1.3, [DOI](https://doi.org/10.1017/CBO9780511542749). -/
public def_wanted HasPropertyT (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] : Prop

/-- **Characterisations of Kazhdan's property (T) for locally compact groups.** A locally compact
topological group $G$ has Kazhdan's property (T) if every continuous unitary representation of $G$
on a Hilbert space that admits almost-invariant unit vectors over compact subsets already admits a
nonzero $G$-invariant vector.

Let $G$ be a locally compact Hausdorff topological group. For a compact subset $Q \subseteq G$ and
$\varepsilon > 0$, a vector $\xi$ of a strongly continuous unitary representation
$(\pi, \mathcal{H})$ of $G$ on a complex Hilbert space $\mathcal{H}$ is $(Q, \varepsilon)$-invariant
if $\xi \ne 0$ and $\|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$ for every $g \in Q$, equivalently
$\sup_{g \in Q} \|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$; the pair $(Q, \varepsilon)$ is a Kazhdan
pair if every such representation admitting a $(Q, \varepsilon)$-invariant vector admits a nonzero
invariant vector; and $(\pi, \mathcal{H})$ almost has invariant vectors if it admits a
$(Q, \varepsilon)$-invariant vector for every compact $Q \subseteq G$ and every $\varepsilon > 0$.
Then $G$ has Kazhdan's property (T) if and only if $G$ admits a Kazhdan pair, and $G$ has Kazhdan's
property (T) if and only if every such representation that almost has invariant vectors admits a
nonzero invariant vector. In both characterisations, the Hilbert spaces range over the same universe
as the group.

Source: Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press, 2008, Chapter 1, §1.1, Definitions 1.1.1 and 1.1.3, [DOI](https://doi.org/10.1017/CBO9780511542749).

Source: D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI](https://doi.org/10.1007/BF01075866) (historical credit).
-/
public theorem_wanted hasPropertyT_spec (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    (❰HasPropertyT❱ G ↔ ∃ (Q : Set G) (ε : ℝ), IsKazhdanPair Q ε) ∧
    (❰HasPropertyT❱ G ↔ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (π : Representation ℂ G E),
      (∀ g : G, ∀ ξ : E, ‖π g ξ‖ = ‖ξ‖) →
      (∀ ξ : E, Continuous fun g => π g ξ) →
      AlmostHasInvariantVectors π → HasNonzeroInvariantVector π)

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
