# Primes per divisor class after a Laurent localization

Let $R$ be a Krull domain with an infinite unique factorization subring $D$ sharing its identity. Suppose $u_1,\ldots,u_r\in R$ are algebraically independent over $D$ and

$$
R[u_1^{-1},\ldots,u_r^{-1}]=D[u_1^{\pm1},\ldots,u_r^{\pm1}]
$$

inside the fraction field of $R$. Assume either $r\ge 2$, or $r=1$ and $D$ has at least $|D|$ height-one prime ideals. Then for each $c\in\operatorname{Cl}(R)$,

$$
\bigl|\{\mathfrak p\in X(R):[\mathfrak p]=c\}\bigr|=|D|,
$$

where $X(R)$ is the set of all height-one primes of $R$.

## Depends on

- [Divisor class group of a Krull domain](divisor-class-group.md)
- [Height of a prime ideal](../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Algebraic independence, commutative-ring version in the Remarks](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md): evaluation at $u_1,\ldots,u_r$ is injective on the polynomial ring over $D$ in the corresponding number of variables.
- [Unique factorization in terms of prime factors](../../factorization-domains/criteria-for-unique-factorization/prime-factor-test.md)

## Proof depends on

- [A presentation of the class group from a Laurent localization](laurent-presentation.md)
- [Divisorial factorization under localization](localization-of-divisors.md)
- [Unique factorization for Laurent polynomials](../../../Algebra/polynomials/univariate-polynomial-arithmetic/unique-factorization-monoid.md)
- [Eisenstein's criterion](../../factorization-domains/factorization-in-polynomial-rings/eisenstein-criterion.md)
- [Prescribing finitely many height-one valuations](height-one-approximation.md)
- [Finite divisorial generation of height-one primes](finite-divisorial-generation.md)

## Expansion

Separate the lower bound for nonpositive combinations of the generating classes (Claim A), the reduction to those combinations and the upper bound using finite generation as divisorial ideals (pp. 15–16).

## Sources

- A. Garcia Elsener, P. Lampe and D. Smertnig, [*Factoriality and class groups of cluster algebras*](https://doi.org/10.1016/j.aim.2019.106858), *Advances in Mathematics* **358** (2019), 106858. Locations in [arXiv:1712.06512v3](https://arxiv.org/pdf/1712.06512v3): Theorem 3.2, pp. 15–16.
