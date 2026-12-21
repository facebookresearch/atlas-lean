# Sheaf condition and gluing of sections

Let $\mathcal C$ be a category and $F$ a $\mathcal C$-valued presheaf on a topological space $X$. $F$ is a sheaf when it is a sheaf for the Grothendieck topology of open covers on the open sets of $X$: for every object $A$ of $\mathcal C$, every open $U$ and every open cover of $U$, each family of maps from $A$ to the values of $F$ on the members of the cover that agree after restriction to smaller opens comes from exactly one map from $A$ to $F(U)$. Here the open sets of $X$, ordered by inclusion, carry the Grothendieck topology in which a family of open subsets of $U$ covers $U$ when every point of $U$ lies in one of them.

## Idea

Local data that agree where they overlap determine a unique global datum. Phrasing this through maps out of an arbitrary object $A$ works in any value category, with no need for elements.

## Statements

- [The sheaf condition for presheaves on a space (`TopCat.Presheaf.IsSheaf`)](the-sheaf-condition-for-presheaves-on-a-space.md)
- [Sheaves in concrete categories glue compatible sections uniquely (`TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing`)](sheaves-in-concrete-categories-glue-compatible-s.md): Specializes the main definition to concrete categories, where it becomes unique gluing of sections.

## In Mathlib

- [A presheaf is a sheaf exactly when its composite with a limit-preserving functor reflecting isomorphisms is one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Forget.lean#L53 "TopCat.Presheaf.isSheaf_iff_isSheaf_comp")
- [On the one-point space, a presheaf is a sheaf exactly when its value on the empty set is terminal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/PUnit.lean#L56 "TopCat.Presheaf.isSheaf_on_punit_iff_isTerminal")
- [The sheaf condition is equivalent to the equalizer condition on products over a cover](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/SheafCondition/EqualizerProducts.lean#L461 "TopCat.Presheaf.isSheaf_iff_isSheafEqualizerProducts")
- [A sieve on an open set $U$ covers $U$ for the Grothendieck topology of open covers exactly when every point of $U$ lies in an open set on which the sieve contains the inclusion into $U$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Spaces.lean#L59 "Opens.mem_grothendieckTopology")
