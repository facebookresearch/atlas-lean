# Every reduction contains a minimal reduction in a Noetherian local ring

Let $(R,\mathfrak m)$ be a Noetherian local ring with residue field $k=R/\mathfrak m$, and let $I$ be an ideal of $R$. For any reduction $J\subseteq I$, there exists an ideal $K\subseteq J$ that is a minimal reduction of $I$. The ideal being reduced remains $I$; the assertion does not say there is a unique such $K$. No infinitude assumption is made on $k$.

## Depends on

- [Minimal reductions and basic ideals](minimal-reduction.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [Minimal reductions and basic ideals](minimal-reduction.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md)
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md)

## Expansion

Choose an image of least vector-space dimension in $I/\mathfrak m I$ among reductions contained in $J$. The proof needs invariance of the reduction condition modulo $\mathfrak m I$ and Nakayama’s lemma for containment to become equality.

## Related results

- [Reduction of an ideal](https://github.com/facebookresearch/atlas-lean/blob/856e1f2b866cfa04aad7dc8987d93dad62d435a3/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md)

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), LMS Lecture Note Series 336, author PDF of 5 July 2024, §8.3, Theorem 8.3.5 and its proof, pp. 163–164 (numbering of the author PDF).
