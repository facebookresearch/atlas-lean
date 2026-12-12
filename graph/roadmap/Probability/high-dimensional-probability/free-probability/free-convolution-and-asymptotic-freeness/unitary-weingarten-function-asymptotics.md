# Leading asymptotics of the unitary Weingarten function

As $d \to \infty$, $d^{\,q + |\sigma|} \operatorname{Wg}(d, \sigma)$ tends to a product, over the cycles of $\sigma$, of signed Catalan numbers.

Let $q \ge 1$ and let $\sigma \in S_q$ have cycles of lengths $\ell_1, \dots, \ell_k$, fixed points counted as cycles of length $1$, so that $|\sigma| = q - k$ is the least number of transpositions whose product is $\sigma$. With the [unitary Weingarten function](weingarten-formula-haar-unitary.md) $\operatorname{Wg}(d, \sigma)$, defined for integers $d \ge q$,

$$
\lim_{d \to \infty} d^{\,q + |\sigma|} \operatorname{Wg}(d, \sigma) = \prod_{i = 1}^{k} (-1)^{\ell_i - 1} c_{\ell_i - 1},
$$

where $c_n = \frac{(2n)!}{n! \, (n + 1)!}$ is the $n$-th Catalan number. In particular $\operatorname{Wg}(d, \sigma) = O(d^{-q - |\sigma|})$ as $d \to \infty$.

## Depends on

- [Weingarten formula for Haar-distributed unitary matrices](weingarten-formula-haar-unitary.md)

## Proof depends on

- [Weingarten formula for Haar-distributed unitary matrices](weingarten-formula-haar-unitary.md)

## Sources

- B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. (2003), 953–982, [DOI](https://doi.org/10.1155/S107379280320917X), read in arXiv:math-ph/0205010v2: §2.4, the function $\operatorname{Moeb}$ of (2.23) and Theorem 2.12 (ii), formula (2.25), p. 15, where the length $|C_i|$ of a cycle is its number of transpositions, $\ell_i - 1$; and Corollary 2.3, p. 8, that $d^{\,q + |\sigma|} \operatorname{Wg}(d, \sigma)$ is an even rational function of $d$ of degree at most $0$.
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), read in the authors' preprint version, Chapter 4, §4.3, Exercise 7 and the decay (4.12), p. 110.
