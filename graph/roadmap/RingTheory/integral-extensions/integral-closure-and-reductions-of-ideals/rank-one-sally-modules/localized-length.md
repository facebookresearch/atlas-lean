# The first Hilbert coefficient from a localized length

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Write $T=A[Qt]\subseteq R=A[It]$ for the Rees algebras in an indeterminate $t$, and $S=IR/IT$ for the graded Sally module. Let $\ell$ denote module length over the indicated ring. Use the Hilbert coefficients $e_i=e_i(I)$ in the signed binomial expansion of the eventual polynomial for $n\mapsto\ell_A(A/I^{n+1})$. For $\mathfrak p=\mathfrak mT$, localize $S$ and $T$ at $T\setminus\mathfrak p$. Then

$$
e_1=e_0-\ell_A(A/I)+\ell_{T_{\mathfrak p}}(S_{\mathfrak p}).
$$

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [The graded Sally module of an ideal relative to a reduction](sally-module.md)
- [Hilbert coefficients in the signed binomial basis](signed-hilbert-coefficients.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [The special fiber of the reduction is a polynomial ring](polynomial-fiber-of-a-minimal-reduction.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Proof depends on

- [The Hilbert function and the length of a Sally component](length-of-a-graded-piece.md)
- [The only possible associated prime of the Sally module](associated-primes.md)
- [Additivity of length in a short exact sequence](../../../local-rings/length-of-modules/length-in-a-short-exact-sequence.md)
- [Prime filtration of a finitely generated module over a Noetherian commutative ring](../../../noetherian-and-artinian-rings/associated-primes-of-modules/prime-filtration-existence.md) for the ungraded filtration statement; the proof needs homogeneous factors with shifts.
- [Hilbert polynomial of a finitely generated graded module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md) for the graded factors over $B$, not over $T$ with degree-zero part $A$.

## Expansion

Construct a graded prime filtration when $S\ne 0$. Compare the factors that survive localization with those contributing to the coefficient of degree $d-1$ in the eventual length of $S_n$. Account for grading shifts, dimension one and the zero module.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Proposition 3(3), p. 60, first equality.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Proposition 2.2(3), p. 5, first equality.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*Sally modules of rank one*](https://arxiv.org/pdf/0708.3426v1), arXiv:0708.3426v1, Proposition 2.2(3), pp. 6–8, especially the shifted factors on pp. 7–8.
