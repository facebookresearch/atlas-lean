# Counting nonzero values on fibers with a nonzero leading coefficient

**Lemma (Bishnoi–Clark–Potukuchi–Schmitt, §3.2, induction step).** Let $R$ be a commutative ring with identity and let $A_1,\ldots,A_n\subset R$ be finite nonempty sets, with $n\ge 2$. Put $A'=A_1\times\cdots\times A_{n-1}$ and $a_n=|A_n|$. Assume that $(u-v)r=0$ implies $r=0$ for distinct $u,v\in A_n$ and $r\in R$. Write a polynomial as

$$
f(t_1,\ldots,t_n)=\sum_{j=0}^e f_j(t_1,\ldots,t_{n-1})t_n^j,
$$

where $f_e\ne 0$ and $0\le e<a_n$. Then

$$
\bigl|\{(x',u)\in A'\times A_n:f(x',u)\ne 0\}\bigr|
\ge (a_n-e)\,\bigl|\{x'\in A':f_e(x')\ne 0\}\bigr|.
$$

## Proof

For each $x'\in A'$ with $f_e(x')\ne 0$, the polynomial $f(x',t_n)$ still has degree $e$. The univariate root bound leaves at least $a_n-e$ nonzero evaluations in that fiber. Fibers over distinct $x'$ are disjoint, so these counts can be added.

## Depends on

- [Regular functions](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/regular-function.md), for formal multivariate polynomials with one output coordinate.
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Proof depends on

- [The root bound for a set with cancellable differences](root-bound-with-cancellable-differences.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* 27 (2018), 310–333. [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §3.2, specialization and fiber count in the induction step for Theorem 1.2, p. 8.
