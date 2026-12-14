# Eventual periodicity of the H-fraction of a quadratic formal series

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

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md) specifies the modulus; the coefficient field is the prime field $\mathbb Z/p\mathbb Z$ in Han's setup (v1, p. 2).
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficient polynomials. Han takes the solutions in the univariate formal series ring (v1, pp. 1–2); Definition 2.1 and Theorem 2.1(i) (p. 5) specify the expansion and its uniqueness.
- [Formal geometric series with zero constant coefficient](../majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), over $K$ with its discrete topology, gives the formal inverse of a denominator with constant coefficient one.
- [Eventually periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md) gives the repetition condition, applied here to the sequence of complete triples.

## Proof depends on

- In Han's proof (v1, pp. 10–13), the reductions lead to a deterministic iteration on polynomial triples of bounded degree over $\mathbb F_p$, so Algorithm 3.3 stops or encounters a previous triple and repeats the corresponding partial data.

## Expansion

Formalize the first conclusion of Theorem 1.1 for the four stated alternatives, keeping finite output distinct from an infinite periodic tail.

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://doi.org/10.1016/j.aim.2016.08.013), *Advances in Mathematics* **303** (2016), 295–321. Locators for [arXiv:1406.1593v1](https://arxiv.org/pdf/1406.1593v1): Theorem 1.1, first conclusion, p. 2; Definition 2.1, (2.1) and Theorem 2.1(i), pp. 5–6; Algorithm 3.3 and the proof of the expansion claim, pp. 11–13.
