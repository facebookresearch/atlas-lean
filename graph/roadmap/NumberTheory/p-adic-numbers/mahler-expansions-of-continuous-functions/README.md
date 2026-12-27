# Mahler expansions of continuous functions

Let $p$ be prime, and let $E$ be a complete ultrametric normed additive commutative group with a bounded $\mathbb Z_p$-module action. For every continuous $f:\mathbb Z_p\to E$, put $\Delta f(x)=f(x+1)-f(x)$ and $a_n=(\Delta^n f)(0)$, with $\Delta^0 f=f$. Then $\sum_{n\geq0}\binom{x}{n}a_n$ converges to $f(x)$ uniformly for $x\in\mathbb Z_p$. Here $\binom{x}{n}$ is the continuous $\mathbb Z_p$-valued binomial polynomial and its product with $a_n$ means scalar multiplication.

## Idea

Taking one forward difference lowers the index of a binomial polynomial by one. At zero this picks out the relevant coefficient, so the values $f(0),\ldots,f(n)$ already determine $a_n$. At a natural number $m$ the sum stops at $n=m$. The coefficients tend to zero, which controls the tails uniformly and extends the identity from the dense natural numbers to all of $\mathbb Z_p$.

## Statements

- [Uniform expansion in p-adic binomial polynomials](uniform-expansion-in-p-adic-binomial-polynomials.md) — `PadicInt.hasSum_mahler`.

## In Mathlib

- [`PadicInt.fwdDiff_tendsto_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/MahlerBasis.lean#L220 "PadicInt.fwdDiff_tendsto_zero") — the forward differences at zero tend to zero.
- [`PadicInt.mahlerEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/MahlerBasis.lean#L353 "PadicInt.mahlerEquiv") — the coefficient map is an isometric linear equivalence onto the sequences tending to zero.
