# Periodicity for a normalized quadratic equation

Let $p$ be prime, $K=\mathbb F_p$ and $A,B,C\in K[x]$ with $B(0)=1$, $C(0)=0$ and $C\ne0$. For a solution $F\in K[[x]]$ of $A+BF+CF^2=0$, the H-fraction terminates or its full sequence of triples $(v_j,k_j,u_{j+1})$ is eventually periodic. In the infinite case this means that some integers $N\ge0$ and $L\ge1$ give equality of the triples at $j$ and $j+L$ for every $j\ge N$. If $A=0$ the expansion is empty.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Prime moduli characterize integer residue fields and domains](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/integer-residue-fields-and-domains.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Hankel continued fraction of a formal power series](hankel-fraction.md)
- [Eventually periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md)

## Proof depends on

- [Existence and uniqueness of the H-fraction](existence-and-uniqueness.md)
- [The transformed quadratic equation for an H-fraction tail](quadratic-tail.md)
- [Degree control for the next polynomial triple](degree-control.md)
- [Coefficient coordinates for polynomials of bounded degree](coordinates-of-bounded-degree-polynomials.md) for the bounded polynomial states.
- [Orbits in a finite set are eventually periodic](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/of-finite-orbit.md) for iteration on a finite set.

## Expansion

Construct the deterministic step on polynomial triples and separate a stop at zero from a repeated state. Bound the three coefficient lists by the initial degree control, and identify the output for a repeated block with the H-fraction triples, including the minus sign on the leading scalar and the passage from $D$ to $(D-1)/x$.

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), Theorem 1.1, p. 2, first conclusion under (i); Algorithm 3.3, Steps 2–4, p. 12, its two remarks and the proof of case (i), (3.11), p. 13, including $A=0$.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Theorem 1.1, p. 2; Algorithm 3.3, p. 11, and proof of case (i), pp. 11–12.
