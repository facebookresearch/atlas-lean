# Restricting scalars on a simple subquotient

Let $A\to B$ be a local homomorphism of commutative local rings with identity. Write $k=\kappa(A)$ and $l=\kappa(B)$ for their residue fields, with the induced map $k\to l$. Let $M$ be a $B$-module with its compatible $A$-action. Suppose $P\subsetneq Q$ are $B$-submodules of $M$ with no $B$-submodule strictly between them. Then their lengths after restriction of scalars satisfy

$$\ell_A(Q)=\ell_A(P)+\ell_k(l).$$

The simple $B$-module $Q/P$ is isomorphic to $l$. Its contribution over $A$ is the dimension of $l$ over $k$, interpreted as $\infty$ if the dimension is infinite. Neither flatness nor finite length is required. The equality uses addition in $\mathbb N\cup\{\infty\}$, not subtraction of lengths.

## Related results

- [A simple subquotient detects a step with no intermediate submodule](https://github.com/facebookresearch/atlas-lean/blob/d9ac0d677fa8b48788be8319be3c55e8e615225c/graph/roadmap/Algebra/modules/simple-and-semisimple-modules/simple-subquotient-and-cover.md)
- [Length under a local change of scalars and the residue-field degree](https://github.com/facebookresearch/atlas-lean/blob/d9ac0d677fa8b48788be8319be3c55e8e615225c/graph/roadmap/RingTheory/local-rings/length-of-modules/local-scalar-restriction.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (19.2)(2), p. 112, where the description of a simple module as a residue field is posed as an exercise, and Theorem (19.9), p. 114, for additivity of length. The local change-of-scalars formula is the Mathlib result below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CovBy.length_restrictScalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L35 "CovBy.length_restrictScalars").
