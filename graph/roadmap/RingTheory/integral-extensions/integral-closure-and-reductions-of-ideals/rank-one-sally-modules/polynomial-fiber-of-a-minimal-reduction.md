# The special fiber of the reduction is a polynomial ring

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Let $T=A[Qt]\subseteq A[t]$ be graded by the power of the indeterminate $t$. With the quotient grading, $B=T/\mathfrak mT$ is isomorphic as a graded $k$-algebra to a polynomial ring in $d$ variables, each of degree one.

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [Testing integral dependence over an ideal in its Rees algebra](../rees-criterion.md)
- [Graded Algebra](../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [Degree-one generators of the Rees algebra](../../../ideals-and-constructions/affine-dilatations/rees-degree-one-generators.md)
- [System of parameters of a Noetherian local ring](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/system-of-parameters.md)

## Expansion

Show that $Q$ is a parameter ideal and use regularity of its generators to describe the relations in its Rees algebra. Check that reducing the relations modulo $\mathfrak m$ leaves no relation among the images of $a_it$ in degree one or higher.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, §1, p. 58, the identification of $B$ following the Rees algebras; §3, p. 63, the basis of $B_1$ and its lifts from $Qt$.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, §1, p. 1, the description of $B$, and §3, p. 8, the linear coordinates.
