# Frobenius roots and the point count for the reduction of $X_0(N)$

Let $N\ge 1$ be an integer, let $p\nmid N$ be prime and let $X/\mathbb F_p$ be the smooth proper geometrically integral reduction of $X_0(N)$. Write $g$ for its genus and $J$ for its Jacobian. For a prime $\ell\ne p$, let $\Phi$ be the endomorphism induced by the $p$-power Frobenius of $J$ on $T_\ell(J(\overline{\mathbb F}_p))$.

The characteristic polynomial $P(t)=\det(tI-\Phi)$ has integer coefficients and degree $2g$. Write $\alpha_1,\ldots,\alpha_{2g}$ for its complex roots, repeated according to multiplicity. Then

$$
\#X(\mathbb F_p)=1-\sum_{i=1}^{2g}\alpha_i+p,
\qquad |\alpha_i|=\sqrt p\quad(1\le i\le 2g).
$$

For $g=0$ the sum is empty.

## Depends on

- [Good reduction of $X_0(N)$ away from the level](good-reduction-of-x0-n.md)
- [Jacobian of a smooth proper curve](../../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md)
- [Rational Tate modules](../../../../algebraic-number-theory/galois-representations/tate-modules/rational-tate-module.md), for the underlying Tate module
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../../../AlgebraicGeometry/grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md), for the induced endomorphism
- [Stacks Project, Tag 03SM](../../../../../AlgebraicGeometry/schemes-and-morphisms/frobenius-and-perfection/frobenius-geometry/absolute-frobenius.md)
- [Characteristic polynomial of an operator](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

## Expansion

Remaining results: the trace formula for the intersection of the Frobenius graph with the diagonal, the induced Frobenius endomorphism on the Jacobian and the absolute values of its roots.

## Sources

- J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AV.pdf), course notes, version 2.0 (16 March 2008), II §1, p. 75, Frobenius convention and Theorem 1.1(b); III §11, pp. 117–118, introduction, Theorem 11.1 and application of Proposition 11.2 to Frobenius. Take the curve to be $X$ and the ground field to be $\mathbb F_p$.
