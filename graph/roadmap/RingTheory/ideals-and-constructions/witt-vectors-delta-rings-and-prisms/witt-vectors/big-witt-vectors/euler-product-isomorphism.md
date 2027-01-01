# The Euler product identifies Witt addition with series multiplication

Let $A$ be a commutative ring with identity. Give the full big Witt ring
$W(A)$ its **Witt addition** and $\Gamma(A)=1+tA[[t]]$ ordinary multiplication
of series. The claim attributed to Hesselholt is that the Euler-product map

$$
\gamma_A:(W(A),+)\longrightarrow \Gamma(A),\qquad
(a_d)_{d\ge 1}\longmapsto\prod_{d\ge 1}(1-a_dt^d)^{-1}
$$

is a natural isomorphism of abelian groups. Explicitly, the claim is that
$\gamma_A$ is bijective, that $\gamma_A(a+b)=\gamma_A(a)\gamma_A(b)$ for
all $a,b\in W(A)$, and that for every unital homomorphism $u:A\to B$ of
commutative rings,

$$
\gamma_B(W(u)(a))=\Gamma(u)(\gamma_A(a))\qquad(a\in W(A)).
$$

Here $W(u)$ applies $u$ to each Witt coordinate and $\Gamma(u)$ applies it
to each series coefficient. There is no torsion restriction on $A$ or $B$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [The Euler-product map on big Witt vectors](euler-product-map.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Isomorphism of groups](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Functor](../../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [The Euler-product map on big Witt vectors](euler-product-map.md), for recovering the factors in order of degree
- [Unique factorization into inverse Witt factors](unique-witt-factorization.md), for bijectivity
- [Big Witt ghost coordinates from the logarithmic derivative](ghost-log-derivative.md) and [the logarithmic derivative of a product](formal-log-derivative-product-rule.md), for comparing the two operations
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [First partial derivatives and the constant coefficient determine a series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/uniqueness-from-first-partials.md), for the quotient of two series over a torsion-free ring
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for specializing universal coordinates over the integers

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Proposition 1.14 and its proof, pp. 14–15 (not read; unverified).
