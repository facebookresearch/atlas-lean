# Locally surjective morphisms of sheaves

Let $\mathcal C$ be a concrete category and $T:F\to G$ a morphism of $\mathcal C$-valued presheaves on a topological space $X$. $T$ is locally surjective when it is locally surjective for the Grothendieck topology of open covers: for every open $U$, every section $t$ of $G$ over $U$ and every $x\in U$, there are an open $V$ with $x\in V\subseteq U$ and a section $s$ of $F$ over $V$ with $T(s)$ equal to the restriction of $t$ to $V$.

## Idea

Surjectivity on sections over a fixed open set is too strong for sheaves; what matters is that every section is hit after shrinking around each point.

## Statements

- [Locally surjective morphisms of presheaves on a space (`TopCat.Presheaf.IsLocallySurjective`)](locally-surjective-morphisms-of-presheaves-on-a.md)
- [Local surjectivity is surjectivity on stalks (`TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks`)](local-surjectivity-is-surjectivity-on-stalks.md): Serves the main definition: it characterises it pointwise.

## In Mathlib

- [Under standard hypotheses on the value category, a morphism of sheaves is locally surjective exactly when it is an epimorphism of sheaves](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/LocallySurjective.lean#L120 "TopCat.Sheaf.isLocallySurjective_iff_epi")
