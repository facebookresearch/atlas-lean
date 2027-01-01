/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Opens

/-!
# Group schemes locally of finite type over a field are equidimensional

The Stacks Project, Lemma 39.8.1 (Tag 045X) (not read; unverified), states that a group scheme
locally of finite type over a field has irreducible components of one dimension, that its
dimension at every point is its dimension, and that at a closed point the local ring has that
dimension. This module states the claim as a wanted theorem.

## Implementation notes

The page on group schemes over a base, a prerequisite, is linked to `groupSchemeCharacterization`,
which characterizes group-object structures in schemes over a base; the statement uses such a
structure, `GrpObj (Over.mk f)` as in Mathlib's group schemes, and not the characterization.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 045X, Lemma 39.8.1)
  (not read; unverified)][stacks-project]
* [The Stacks project authors, *The Stacks Project* (Tag 0055, Definition 5.10.1)
  (not read; unverified)][stacks-project]
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.GroupSchemeEquidimensional

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- **Group schemes locally of finite type over a field are equidimensional.** The Stacks
Project, Lemma 39.8.1 (Tag 045X) (not read; unverified), states that if `G` is a group scheme
over a field `k` whose structure morphism `G ⟶ Spec k` is locally of finite type, then `G` is
equidimensional, that is, all irreducible components of `G` have the same dimension, and
$\dim G = \dim_g G$ for every point $g$ of `G`, and that for every closed point $g$ of `G`,
$\dim G$ equals the Krull dimension of the local ring $\mathcal{O}_{G,g}$. The Stacks Project,
Definition 5.10.1 (Tag 0055) (not read; unverified), defines $\dim G$, the Krull dimension of
the underlying topological space of `G`, and $\dim_g G$, the dimension of `G` at $g$.

In this statement the structure morphism is `f`, and the group structure is a group-object
structure on `f` in schemes over `Spec k` (`GrpObj (Over.mk f)`). $\dim G$ is
`topologicalKrullDim` of the underlying space, the supremum of the lengths $n$ of chains
$Z_0 \subsetneq Z_1 \subsetneq \cdots \subsetneq Z_n$ of irreducible closed subsets, and an
irreducible component is given the dimension of its subspace. The dimension $\dim_g G$, the least
value of $\dim U$ as $U$ runs over the open neighbourhoods of $g$, is written as their infimum,
which is attained, and the Krull dimension of the local ring is `ringKrullDim` of the stalk.

Source: [The Stacks project authors, *The Stacks Project* (Tag 045X, Lemma 39.8.1)
(not read; unverified)][stacks-project].

Source: [The Stacks project authors, *The Stacks Project* (Tag 0055, Definition 5.10.1)
(not read; unverified)][stacks-project]. -/
theorem_wanted equidimensional_of_grpObj {k : Type u} [Field k] {G : Scheme.{u}}
    (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)] [LocallyOfFiniteType f] :
    (∀ Z ∈ irreducibleComponents G, ∀ Z' ∈ irreducibleComponents G,
      topologicalKrullDim Z = topologicalKrullDim Z') ∧
    (∀ g : G, topologicalKrullDim G =
      ⨅ U : TopologicalSpace.OpenNhdsOf g, topologicalKrullDim U) ∧
    ∀ g : G, IsClosed ({g} : Set G) → topologicalKrullDim G = ringKrullDim (G.presheaf.stalk g)

end WantedExt.AlgebraicGeometry.GroupSchemeEquidimensional
