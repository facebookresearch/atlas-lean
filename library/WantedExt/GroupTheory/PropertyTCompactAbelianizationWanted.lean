/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.KazhdanPropertyT
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Groups with property (T) have compact abelianization

This file states that a locally compact Hausdorff group with Kazhdan's property (T) has compact
abelianization, and that a discrete group with property (T) has finite abelianization.
-/

public section

namespace WantedExt.GroupTheory.PropertyTCompactAbelianizationWanted

open MathlibExt.GroupTheory.KazhdanPropertyTWanted

universe u

/-- **Groups with property (T) have compact abelianization.** The page credits the following
statement to B. Bekka, P. de la Harpe and A. Valette (*Kazhdan's Property (T)*, Chapter 1,
Corollary 1.3.6; not read; unverified). Let $G$ be a locally compact Hausdorff group with Kazhdan's
property (T). Then $G / \overline{[G, G]}$ is compact. In particular, if $G$ is discrete, then
$G / [G, G]$ is finite.

Here property (T) is `HasPropertyT`, the existence of a Kazhdan pair, tested on complex Hilbert
spaces in the universe of $G$. The commutator subgroup $[G, G]$ is `commutator G`, its closure
$\overline{[G, G]}$ is `Subgroup.topologicalClosure`, and the quotient $G / \overline{[G, G]}$
carries the quotient topology.

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)* (Chapter 1,
Corollary 1.3.6)][bekka2008kazhdan] (not read; unverified). -/
public theorem_wanted compactSpace_quotient_closure_commutator_of_hasPropertyT (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hG : HasPropertyT G) :
    CompactSpace (G ⧸ (commutator G).topologicalClosure) ∧
      (DiscreteTopology G → Finite (G ⧸ commutator G))

end WantedExt.GroupTheory.PropertyTCompactAbelianizationWanted
