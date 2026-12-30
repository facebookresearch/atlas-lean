# Polynomial model and uniqueness of the open-string Fock space

Let $D\ge1$, $p\in\mathbb R^D$, $\alpha'>0$ and $\eta=\mathrm{diag}(-1,1,\dots,1)$. An *oscillator module at momentum* $p$ is a complex vector space $V$ with linear operators $\alpha_m^\mu$, $m\in\mathbb Z$, $0\le\mu<D$, such that $\alpha_0^\mu$ is multiplication by $\sqrt{2\alpha'}\,p^\mu$ and

$$
[\alpha_m^\mu,\alpha_n^\nu]=m\,\eta^{\mu\nu}\delta_{m+n,0}\qquad(m,n\ne0).
$$

A *vacuum* of $V$ is a vector $v\ne0$ with $\alpha_m^\mu v=0$ for all $m>0$ and all $\mu$.

Let $P$ be the complex polynomial ring in the variables $x_{m,\mu}$ with $m\ge1$ and $0\le\mu<D$.

1. With $\alpha_0^\mu$ as above and, for $m\ge1$,

    $$
    \alpha_{-m}^\mu f=x_{m,\mu}f,\qquad \alpha_m^\mu f=m\,\eta^{\mu\mu}\,\frac{\partial f}{\partial x_{m,\mu}}\qquad(\text{no sum over }\mu),
    $$

    $P$ is an oscillator module at momentum $p$, and $1$ is a vacuum.
2. If $V$ is an oscillator module at momentum $p$ with a vacuum $v$, there is exactly one linear map $P\to V$ that commutes with all $\alpha_m^\mu$ and sends $1$ to $v$. It is injective, and its image is the span of the vectors $\alpha_{-m_1}^{\mu_1}\cdots\alpha_{-m_k}^{\mu_k}v$ with $k\ge0$ and all $m_i>0$.
3. The only subspaces of $P$ that are mapped into themselves by all $\alpha_m^\mu$ are $0$ and $P$, and every vacuum of $P$ is a constant.

So there is an oscillator module at momentum $p$ that is spanned by products of creation operators $\alpha_{-m}^\mu$, $m\ge1$, applied to a vacuum. It is unique up to exactly one isomorphism that preserves the vacuum vector, and the products of creation operators applied to the vacuum, one for each finite multiset of pairs $(m,\mu)$ with $m\ge1$, form a basis.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), in infinitely many variables

## Proof depends on

None.

## Related results

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md), which is this module for $D\ge2$
- [Weyl algebra of polynomial differential operators](../../../../Algebra/associative-algebras/weyl-algebra.md), for finitely many variables

## Expansion

The proof moves the operators $\alpha_m^\mu$ with $m>0$ to the right and uses that some product of derivatives of a nonzero polynomial is a nonzero constant. A source check compares the normalization with the cited lectures.

## Sources

- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 2 (not read; unverified), for the representation of the oscillator algebra on polynomials, as background.
- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified), for the covariant oscillators, as background.

The statement in this form and its proof are derived here.
