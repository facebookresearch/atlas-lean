# Kindler–Safra junta approximation theorem

Every Boolean function whose Fourier weight above degree $k$ is $\varepsilon$ is $(1 + o(1))\varepsilon$-close to a junta on a number of coordinates depending only on $k$.

## Statement

For every integer $k \ge 1$ there is $J = J(k)$ such that the following holds. If a Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ satisfies

$$
\mathbf{W}^{> k}[f] = \sum_{|S| > k} \widehat{f}(S)^2 = \varepsilon,
$$

then there is a Boolean function $g : \{-1, 1\}^n \to \{-1, 1\}$ depending on at most $J$ coordinates with $\Pr_{x \sim U_n}[f(x) \ne g(x)] \le (1 + o(1))\varepsilon$, where $o(1) \to 0$ as $\varepsilon \to 0$.

## Expansion

Split the statement along the structure of Part III of Kindler's thesis:

1. *Biased FKN theorem*: state and prove the biased FKN theorem of Chapter 15 as its own planned page.
2. *High-frequency FKN theorem*: state and prove Theorem 16.1 as its own planned page.
3. *Junta approximation*: derive Theorem 12.3, with its $(1 + o(1))\varepsilon$ bound and coordinate count $J(k)$, from Theorem 16.1.

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)
- [Bourgain's Fourier tail bound for low-influence Boolean functions](bourgain-fourier-tail-bound.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)

## Background

- [Majority Is Stablest](../../../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md): Invariance-principle counterpart for low-influence functions in hardness of approximation.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, Theorem 12.3 (proved through Theorem 16.1), [https://www.cs.huji.ac.il/~gkindler/papers/thesis.pdf](https://www.cs.huji.ac.il/~gkindler/papers/thesis.pdf).
