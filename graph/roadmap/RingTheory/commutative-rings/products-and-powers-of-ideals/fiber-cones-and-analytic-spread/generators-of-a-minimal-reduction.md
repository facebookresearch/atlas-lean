# Generators of a minimal reduction extend to intermediate ideals

Let $(R,\mathfrak m)$ be a Noetherian local ring with residue field $k=R/\mathfrak m$, and let $I$ be an ideal of $R$. If $J$ is a minimal reduction of $I$, then $J\cap\mathfrak m I=\mathfrak m J$. Moreover, for every ideal $K$ with $J\subseteq K\subseteq I$, each minimal generating set of $J$ can be extended to a minimal generating set of $K$.

## Depends on

- [Minimal reductions and basic ideals](minimal-reduction.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [Minimal reductions and basic ideals](minimal-reduction.md)
- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Expansion

The proof first lifts a basis of the image of $J$ in $I/\mathfrak m I$, using the invariance of reduction under changes modulo $\mathfrak m I$. For an intermediate ideal one needs basis extension after passing to the residue field.

## Related results

- [Reduction of an ideal](https://github.com/facebookresearch/atlas-lean/blob/856e1f2b866cfa04aad7dc8987d93dad62d435a3/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md)

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), LMS Lecture Note Series 336, author PDF of 5 July 2024, §8.3, Proposition 8.3.3(1)–(2), p. 163.
