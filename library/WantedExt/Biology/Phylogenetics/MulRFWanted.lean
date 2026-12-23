/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MulRF
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace Phylogenetics.MulRF

open MajorityRulePlus MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- Let `P` be a finite profile of unrooted trees, possibly unresolved, whose leaves are
pairs of a species in a finite set `S` and a copy index in a finite set `X`. Each tree uses
its own nonempty subset of these pairs. Trees are considered up to suppression of degree-two
vertices. Repeated inputs count with multiplicity. A candidate `T` is an unrooted binary tree
with leaves labelled bijectively by `S`.

For each input `M`, restrict `T` to the species present in `M` and extend it by attaching
each species' copies as a star at its leaf. Count the fewest internal edge contractions and
inverse refinements from `M` to this extension. Then `T` minimises the sum of these distances
if and only if it minimises the sum of ordinary Robinson–Foulds distances to the reduced
inputs. To reduce `M`, contract each internal edge with a species on both sides and retain
one leaf per species. Ordinary distance counts the bipartitions in the symmetric difference
between the restricted candidate and the reduced tree.

Equivalently, `T` maximises the sum, over `M`, of the numbers of bipartitions shared by the
restricted candidate and `M` itself. An edge of `M` induces a bipartition exactly when its sides
have disjoint species sets. Pendant edges count too; each bipartition counts once. All three
optimisations range over the same binary candidates, and a one-species restriction has no
bipartitions.

Source: [E. K. Molloy and T. Warnow, *FastMulRFS: fast and accurate species tree estimation
under generic gene duplication and loss models* (§§2.2–2.4, Definition 1, Theorem 2 and
appendix Lemma 13) (not read; unverified)][molloy2020fastmulrfs]. -/
public theorem_wanted optimalMulRF_iff_reducedRF_iff_maximumSupport
    {ι S X : Type} [Fintype ι] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    (P : ι → InputTree (S × X)) (T : UnrootedBinaryTree S) :
    let original := fun U => ∑ i, editDistance (P i) U
    let reduced := fun U => ∑ i, reducedRF (P i) U
    let support := fun U => ∑ i, (restrictedSplits (P i) U ∩ inducedSplits (P i)).card
    (IsMinOn original Set.univ T ↔ IsMinOn reduced Set.univ T) ∧
      (IsMinOn original Set.univ T ↔ IsMaxOn support Set.univ T)

end Phylogenetics.MulRF
