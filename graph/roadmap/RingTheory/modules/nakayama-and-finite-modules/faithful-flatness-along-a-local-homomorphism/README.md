# Faithful flatness along a local homomorphism

Let $A$ and $B$ be commutative local rings with identity, with maximal ideals $\mathfrak m$ and $\mathfrak n$, and let $A\to B$ be a local homomorphism, so that the image of $\mathfrak m$ lies in $\mathfrak n$. A finitely generated $B$-module $M$, viewed as an $A$-module through this map, is faithfully flat over $A$ if and only if it is flat over $A$ and nonzero.

## Idea

For a flat module over the local ring $A$, faithful flatness comes down to the single fibre $M/\mathfrak mM$ being nonzero. Because the map is local, $\mathfrak mM$ lies in $\mathfrak nM$, and Nakayama's lemma over $B$ makes $M/\mathfrak nM$ nonzero for a nonzero finite $B$-module. Finite generation is over $B$, not over $A$. Taking $M=B$ gives the second statement: a flat local homomorphism of local rings is faithfully flat.

## Statements

- [Testing faithful flatness over the source for a finite module over the target](finite-module-over-the-target.md)
- [A flat local homomorphism of local rings is faithfully flat](flat-local-ring-map.md), the case $M=B$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (10.19), p. 62, with solution p. 193.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the algebra case](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Algebra.lean#L60).
