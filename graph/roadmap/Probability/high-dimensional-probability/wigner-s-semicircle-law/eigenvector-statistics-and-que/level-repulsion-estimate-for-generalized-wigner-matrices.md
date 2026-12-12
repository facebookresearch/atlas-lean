# Level repulsion estimate for generalized Wigner matrices

A generalized Wigner ensemble satisfies the **level repulsion estimate** at an energy when two eigenvalues are unlikely to fall in a window far below the mean spacing there, with a polynomial gain over the window's size.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) with eigenvalues $\lambda_1 \le \dots \le \lambda_N$, and let $\gamma_1 \le \dots \le \gamma_N$ be the [classical semicircle quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md). Fix an energy $E$ with $\gamma_k \le E \le \gamma_{k+1}$ for some $k \in \llbracket 1, N\rrbracket$, and write $\hat k = \min(k, N - k + 1)$.

**Definition (Bourgade–Yau, Definition 5.1).** The ensemble **satisfies the level repulsion estimate at the energy $E$** if there is an $\alpha_0 > 0$ such that for every $\alpha \in (0, \alpha_0)$ there is a $\delta > 0$ with

$$
\mathbb{P}\Bigl(\bigl|\bigl\{j : \lambda_j \in [E - N^{-2/3-\alpha}\hat k^{-1/3},\, E + N^{-2/3-\alpha}\hat k^{-1/3}]\bigr\}\bigr| \ge 2\Bigr) \le N^{-\alpha-\delta}.
$$

It **satisfies the level repulsion estimate uniformly** if this holds at every energy $E \in (-2, 2)$.

The window $N^{-2/3-\alpha}\hat k^{-1/3}$ is $N^{-\alpha}$ times the typical spacing $N^{-2/3}\hat k^{-1/3}$ at $E$, so the expected number of eigenvalues in it is of order $N^{-\alpha}$, and that first-moment bound already bounds the probability of finding even one. What the estimate adds is the factor $N^{-\delta}$: the probability of finding two is smaller than that bound, so eigenvalues do not sit at distances far below the local spacing. The $\delta$ may depend on $\alpha$, and the estimate is a hypothesis of the [eigenvector comparison theorem](eigenvector-comparison-theorem.md), required there of one of the two ensembles only, and only at the energies of the indices compared.

The estimate is known near the edge, for $\hat k \le N^{1/4}$, and in the bulk, where it follows from the universality of gap statistics; in the intermediate regime $\llbracket N^{1/4}, N^{1-\delta}\rrbracket$ the source reports that it had not been written down, and assumes it on the index region $\mathbb{T}_N$ its eigenvector theorems use.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 5, Definition 5.1 and the discussion following it.
- P. Bourgade, L. Erdős and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), the paper Bourgade–Yau credit for the level repulsion estimate near the edge.
- L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, Bull. Amer. Math. Soc. (N.S.) 49 (2012), no. 3, 377–414, [DOI](https://doi.org/10.1090/S0273-0979-2012-01372-1), the survey Bourgade–Yau credit for the estimate in the bulk, through the universality of gap statistics.
