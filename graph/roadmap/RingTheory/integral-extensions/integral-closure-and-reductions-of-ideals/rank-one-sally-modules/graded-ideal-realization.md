# Realizing the Sally module as a proper homogeneous ideal

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Write $T=A[Qt]\subseteq R=A[It]$ for the Rees algebras in an indeterminate $t$, and $S=IR/IT$ for the graded Sally module. Put $B=T/\mathfrak mT$, a standard graded polynomial ring in $d$ variables over $k$. Let $\ell$ denote module length over the indicated ring. Use the Hilbert coefficients $e_i=e_i(I)$ in the signed binomial expansion of the eventual polynomial for $n\mapsto\ell_A(A/I^{n+1})$. If $e_1=e_0-\ell_A(A/I)+1$, there is a proper homogeneous ideal $\mathfrak a\subsetneq B$ with $S\cong\mathfrak a$ as graded $T$-modules. Use the inherited grading on $\mathfrak a$ and the action through $T\to B$.

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [The graded Sally module of an ideal relative to a reduction](sally-module.md)
- [Hilbert coefficients in the signed binomial basis](signed-hilbert-coefficients.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [The special fiber of the reduction is a polynomial ring](polynomial-fiber-of-a-minimal-reduction.md)
- [Testing membership in a homogeneous ideal by degree](../../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Hom Struct](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/hom-struct.md)

## Proof depends on

- Narita’s nonnegativity of $e_2(I)$ for dimension at least two, needed to force the shift to vanish in the nonfree case (as used in the proof of Theorem 2.4, arXiv:0708.3426v1, p. 10).
- [The numerical test for a Sally module of rank one](rank-one-test.md)
- [The only possible associated prime of the Sally module](associated-primes.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [Homogeneous components of the Sally module](homogeneous-pieces.md)
- [The Hilbert function and the length of a Sally component](length-of-a-graded-piece.md)
- [Hilbert polynomial of a finitely generated graded module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Expansion

In the free case identify the shift using $S_1$ and realize it by a linear principal ideal. Otherwise construct a graded ideal model up to shift, remove common factors and bound the height from below by two. Compare the second Hilbert coefficient and use its nonnegativity to eliminate the shift.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Theorem 5, p. 61, only (1) implies (2), and the application on p. 62.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Theorem 2.4, p. 6, and §3, p. 7, the forward application.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*Sally modules of rank one*](https://arxiv.org/pdf/0708.3426v1), arXiv:0708.3426v1, Theorem 2.4, pp. 9–10, the free and nonfree cases.
