# Cofibrations lift against trivial fibrations

This is axiom CM4b of a [model category](lifting-and-factorization-for-three-map-classes.md).

Let $i:A\to B$ and $p:X\to Y$ be morphisms in a model category. If $i$ is a cofibration and $p$ is both a fibration and a weak equivalence, then $i$ has the left lifting property with respect to $p$. Explicitly, for every $f:A\to X$ and $g:B\to Y$ with $p\circ f=g\circ i$, there exists a morphism $d:B\to X$ such that

$$
d\circ i=f,\qquad p\circ d=g.
$$

## Sources

- Mathlib, [`HomotopicalAlgebra.ModelCategory.cm4b`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/ModelCategory/Basic.lean#L54-L55), with the [lifting property for two arrows](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Basic.lean#L40-L46).
