# The sum-check protocol

Let $m$ be a positive integer, let $d$ be a nonnegative integer, let $\mathbb{F}$ be a finite field, let $g$ be a polynomial in $m$ variables over $\mathbb{F}$ whose degree in each variable is at most $d$, and let $K \in \mathbb{F}$. The verifier has oracle access to $g$. The sum-check protocol checks the claim

$$
K = \sum_{x \in \{0,1\}^m} g(x).
$$

It has one round for each variable. After challenges $r_1,\ldots,r_{i-1} \in \mathbb{F}$ have been chosen, the prover sends a univariate polynomial $g_i(X)$ claimed to equal

$$
\sum_{x_{i+1},\ldots,x_m \in \{0,1\}}
g(r_1,\ldots,r_{i-1},X,x_{i+1},\ldots,x_m).
$$

The verifier rejects unless $\deg g_i \le d$ and, in the first round, $g_1(0)+g_1(1)=K$, or in a later round, $g_i(0)+g_i(1)=g_{i-1}(r_{i-1})$. It then chooses $r_i$ uniformly from $\mathbb{F}$. After the last challenge, the verifier evaluates $g$ once and accepts exactly when $g_m(r_m)=g(r_1,\ldots,r_m)$ and all earlier checks passed.

## Depends on

- [The class IP](../../../complexity-classes/time-and-space-complexity-classes/ip.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Justin Thaler, *Proofs, Arguments, and Zero-Knowledge*, manuscript dated July 18, 2023, Section 4.1, “Description of Sum-Check Protocol,” pp. 33–36, and Remark 4.2, p. 38.
