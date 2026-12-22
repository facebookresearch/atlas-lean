# Fourier coefficients of level-one Eisenstein series

Let $k\geq3$ be an even natural number. Write the normalized level-one Eisenstein series of weight $k$ as $E_k(z)=\sum_{m\geq0}a_m q^m$, with $q=\exp(2\pi i z)$ for $z$ in the upper half-plane. Its constant coefficient is $a_0=1$. For $m\geq1$ the coefficient is $a_m=-(2k/B_k)\,\sigma_{k-1}(m)$, where $B_k$ is the $k$th Bernoulli number and $\sigma_{k-1}(m)=\sum_{d\mid m,\ d>0}d^{k-1}$.

## Idea

The divisor sum reflects the different factorizations of a Fourier index: terms indexed by two positive integers $u,v$ contribute to the same power $q^m$ precisely when $uv=m$. For example $B_4=-1/30$, so the coefficient of $q^2$ in $E_4$ is $240(1+2^3)=2160$. The constant term comes from normalization and is not obtained by substituting zero into the divisor-sum formula.

## Statements

- [Divisor sums give the Fourier coefficients at positive indices](divisor-sums-give-the-positive-fourier-coefficie.md) — `EisensteinSeries.E_qExpansion_coeff`.

## In Mathlib

- [`EisensteinSeries.q_expansion_bernoulli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean#L298 "EisensteinSeries.q_expansion_bernoulli") — the analytic expansion identifies the power series whose coefficients are being read.
