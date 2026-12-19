# The only possible associated prime of the Sally module

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Write $T=A[Qt]\subseteq R=A[It]$ for the Rees algebras in an indeterminate $t$, and $S=IR/IT$ for the graded Sally module. Put $\mathfrak p=\mathfrak mT$. Then

$$
\operatorname{Ass}_T S\subseteq\{\mathfrak p\}.
$$

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [The graded Sally module of an ideal relative to a reduction](sally-module.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-nonempty.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [The special fiber of the reduction is a polynomial ring](polynomial-fiber-of-a-minimal-reduction.md)

## Proof depends on

- [A Rees algebra over a Noetherian ring is Noetherian](../../../ideals-and-constructions/affine-dilatations/noetherian-rees-algebra.md)
- [Depth of a module over a local ring](../../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Expansion

Use annihilation by a power of $\mathfrak m$ to bound the associated primes from below. Establish the Cohen–Macaulay and dimension statements for $T$ and $IT$, then localize the defining exact sequence at an associated prime and apply the depth lemma to bound its height. Treat the zero module separately.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Proposition 3(1), p. 60, the inclusion.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Proposition 2.2(1), p. 5.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*Sally modules of rank one*](https://arxiv.org/pdf/0708.3426v1), arXiv:0708.3426v1, Proposition 2.2(1), p. 6, the depth argument.
