/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.KazhdanPropertyT
public import MathlibExt.GroupTheory.PropertyFH
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The Delorme–Guichardet theorem

This file states the Delorme–Guichardet theorem: for a locally compact Hausdorff topological group,
Kazhdan's property (T) and property (FH), the existence of a fixed point for every continuous action
by affine isometries on a real Hilbert space, are equivalent when the group is $\sigma$-compact.

## Main statements

* `MathlibExt.GroupTheory.DelormeGuichardetWanted.delorme_guichardet`: the equivalence for
  $\sigma$-compact groups and its two directions.

## Conventions

Property (T) is `MathlibExt.GroupTheory.KazhdanPropertyTWanted.HasPropertyT`, for locally compact
Hausdorff topological groups. Property (FH) is `MathlibExt.GroupTheory.HasPropertyFH`, for
continuous actions on real Hilbert spaces in the universe of the group.
-/

public section

namespace MathlibExt.GroupTheory.DelormeGuichardetWanted

open MathlibExt.GroupTheory.KazhdanPropertyTWanted (HasPropertyT)

universe u

/-- **Delorme–Guichardet theorem.** Let $G$ be a locally compact Hausdorff topological group. If $G$
is $\sigma$-compact, then $G$ has Kazhdan's property (T) if and only if it has property (FH). More
precisely, $G$ has property (FH) whenever it has property (T), and $G$ has property (T) whenever it
is $\sigma$-compact and has property (FH).

Here $G$ has property (T) when it admits a Kazhdan pair: a compact set $Q \subseteq G$ and a real
number $\varepsilon > 0$ such that every strongly continuous unitary representation $\pi$ of $G$
on a complex Hilbert space in the universe of $G$ with a $(Q, \varepsilon)$-invariant vector, a
nonzero vector $\xi$ with $\|\pi(g)\xi - \xi\| < \varepsilon \|\xi\|$ for every $g \in Q$, has a
nonzero vector fixed by every $\pi(g)$. And $G$ has property (FH) when every action of $G$ by
affine isometries on a real Hilbert space in the universe of $G$ whose orbit maps
$g \mapsto g \cdot v$ are continuous has a fixed point.

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 2, Theorem
2.12.4)][bekka2008kazhdan] (not read; unverified). -/
public theorem_wanted delorme_guichardet (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    (SigmaCompactSpace G → (HasPropertyT G ↔ HasPropertyFH G)) ∧
      (HasPropertyT G → HasPropertyFH G) ∧
      (SigmaCompactSpace G → HasPropertyFH G → HasPropertyT G)

end MathlibExt.GroupTheory.DelormeGuichardetWanted
