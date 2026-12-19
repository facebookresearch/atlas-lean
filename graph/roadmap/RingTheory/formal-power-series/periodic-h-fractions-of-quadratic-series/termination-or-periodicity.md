# Termination or eventual periodicity of a quadratic H-fraction

Let $p$ be a prime and put $K=\mathbb F_p=\mathbb Z/p\mathbb Z$. Let $F\in K[[x]]$ be a given solution of

$$
A+BF+CF^2=0,\qquad A,B,C\in K[x].
$$

Suppose that at least one of the following holds:

1. $B(0)=1$ and $C$ is a nonzero polynomial with $C(0)=0$.
2. $B(0)=1$ and $C$ is the zero polynomial.
3. $B(0)=1$, $C(0)\ne 0$, and $A(0)=0$.
4. $p$ is odd, $B$ is the zero polynomial, $C(0)=1$, and $x^{2k+1}$ divides $A+a^2x^{2k}$ for some integer $k\ge 0$ and some $a\in K\setminus\{0\}$.

An **H-fraction** is Han's super continued fraction with parameter $\delta=2$. In terms of its series tails $F_0=F,F_1,\ldots$, a nonzero tail has the form

$$
F_j=\frac{v_j x^{k_j}}{1+xu_{j+1}(x)-x^{k_j+2}F_{j+1}},
$$

where $v_j\in K\setminus\{0\}$, $k_j$ is a nonnegative integer, and $u_{j+1}\in K[x]$ is zero or has degree at most $k_j$. The denominator has constant coefficient one, so the quotient is taken in $K[[x]]$.

Under these hypotheses the H-fraction of $F$ exists. It either terminates or has ultimately periodic partial data. Termination means that some $F_j=0$ and no further triple is recorded; the expansion of the zero series is empty. In the infinite case set $T_j=(v_j,k_j,u_{j+1})$. There are integers $N\ge 0$ and $L\ge 1$ such that $T_{j+L}=T_j$ for every $j\ge N$.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Prime moduli characterize integer residue fields and domains](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/integer-residue-fields-and-domains.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Hankel continued fraction of a formal power series](hankel-fraction.md)
- [Formal geometric series with zero constant coefficient](../majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), over the discrete coefficient field.
- [Eventually periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md)
- [Divisibility of a polynomial by a power of the variable](polynomial-divisibility-by-a-monomial.md) for the divisibility test in alternative 4.

## Proof depends on

- [Order of a product of formal power series](../units-order-and-completion/order-of-a-product.md), to determine the order in alternative 4.
- [Divisibility of a series by a power of the variable](../units-order-and-completion/divisibility-by-a-power-of-the-variable.md), to test low coefficients in the substituted equation.
- Polynomiality of the first substitution for a nonzero tail $F=vx^j/(D-x^{j+2}G)$ when $x^j\mid A$: show that $AD^2+Bvx^jD+Cv^2x^{2j}$ is divisible by $x^{2j+2}$ using the equation for $F$ and the polynomial divisibility test above.
- Normalization of the resulting equation for $G$ in the two branches of alternative 3 and after cancellation of a common power in alternative 4 (Han, proof of Theorem 1.1, pp. 13–14 of the author’s manuscript).
- [Existence and uniqueness of the H-fraction](existence-and-uniqueness.md)
- [Periodicity for a normalized quadratic equation](normalized-quadratic-series.md)
- [The transformed quadratic equation for an H-fraction tail](quadratic-tail.md), only for the normalized iteration, not the initial substitution in alternatives 3 and 4.
- [Ultimate periodicity is unaffected by a finite prefix](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic-append-iff.md)
- [Power series over a domain form a domain](../units-order-and-completion/power-series-over-a-domain.md)

## Expansion

Use the normalized iteration for alternative 1. Supply the rational-series argument for alternative 2 and for $A=0$ in alternative 3. In the remaining part of alternative 3 separate the branches by the given constant coefficient, including in characteristic two. In alternative 3 compute the constant term of the new linear coefficient separately for $F(0)=0$ and $F(0)\ne0$. In alternative 4 take $j=k$ and the leading coefficient from the given series. Establish divisibility of all three transformed coefficients by $x^k$, cancel it and only then scale the linear coefficient to constant term one. Check that restoring a removed initial triple preserves the finite or eventually periodic conclusion.

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), Theorem 1.1, (1.2), p. 2, four alternatives and first conclusion; Definition 2.1 and Theorem 2.1(i), pp. 5–6; Algorithm 3.3, pp. 12–13, and proof of Theorem 1.1, pp. 13–14, including (3.12)–(3.14).
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Theorem 1.1, first conclusion, p. 2; Definition 2.1, (2.1) and Theorem 2.1(i), pp. 5–6; Algorithm 3.3 and the proof of the expansion claim, pp. 11–13.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://doi.org/10.1016/j.aim.2016.08.013), *Advances in Mathematics* **303** (2016), 295–321 (not read; unverified).
