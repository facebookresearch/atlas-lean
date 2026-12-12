# Weingarten formula for Haar-distributed unitary matrices

The expectation of a product of entries of a Haar-distributed unitary matrix and of conjugated entries is a sum over pairs of permutations, weighted by the unitary Weingarten function.

Let $q \ge 1$ and $d \ge q$ be integers, and let $U = (U_{ij})_{i, j = 1}^{d}$ be a random matrix distributed according to the normalized [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) of the unitary group $U(d)$. For a permutation $\sigma$ in the symmetric group $S_q$ of $\{1, \dots, q\}$, the **unitary Weingarten function** is

$$
\operatorname{Wg}(d, \sigma) = \frac{1}{(q!)^2} \sum_{\lambda \vdash q} \frac{\chi_\lambda(1)^2 \, \chi_\lambda(\sigma)}{s_{\lambda, d}(1)},
$$

where $\lambda$ runs over the partitions of $q$, $\chi_\lambda$ is the irreducible character of $S_q$ indexed by $\lambda$, and $s_{\lambda, d}(1)$ is the Schur polynomial of $\lambda$ in $d$ variables evaluated at $(1, \dots, 1)$, which is the dimension of the irreducible representation of $U(d)$ indexed by $\lambda$. Then, for all indices $i_1, \dots, i_q, i'_1, \dots, i'_q, j_1, \dots, j_q, j'_1, \dots, j'_q \in \{1, \dots, d\}$,

$$
\mathbb{E}\Bigl[U_{i_1 j_1} \cdots U_{i_q j_q} \, \overline{U_{i'_1 j'_1}} \cdots \overline{U_{i'_q j'_q}}\Bigr] = \sum_{\sigma, \tau \in S_q} \Bigl(\prod_{r = 1}^{q} \delta_{i_r i'_{\sigma(r)}} \, \delta_{j_r j'_{\tau(r)}}\Bigr) \operatorname{Wg}(d, \sigma \tau^{-1}).
$$

The expectation of a product of $q$ entries of $U$ and $q'$ conjugated entries, with $q, q' \ge 1$ and $q \ne q'$, is $0$.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Schur–Weyl duality: the symmetric group side](../../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/sym-action-range-eq-centralizer-gl-actio.md)

## Sources

- B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. (2003), 953–982, [DOI](https://doi.org/10.1155/S107379280320917X), read in arXiv:math-ph/0205010v2, §2.1: the vanishing for $q \ne q'$ (p. 4), Theorem 2.1 and the formula (2.2) for $\operatorname{Wg}$ (p. 5).
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), read in the authors' preprint version, Chapter 4, §4.3, the Weingarten convolution formula (4.11), p. 109.
