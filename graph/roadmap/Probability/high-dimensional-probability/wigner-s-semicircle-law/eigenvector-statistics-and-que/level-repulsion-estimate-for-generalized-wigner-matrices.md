# Level repulsion estimate for generalized Wigner matrices

A generalized Wigner ensemble satisfies the **level repulsion estimate** at an energy when two eigenvalues are unlikely to fall in a window far below the mean spacing there, with a polynomial gain over the first-moment bound.

Let $(H_N)_{N \ge 2}$ be a sequence of generalized Wigner matrices, $H_N$ of size $N$ with eigenvalues $\lambda_1 \le \dots \le \lambda_N$, and let $\gamma_1 \le \dots \le \gamma_N$ be the [classical semicircle quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md). For an energy $E$ and a size $N$, let $k = k(E, N) \in \llbracket 1, N - 1\rrbracket$ be an index with $\gamma_k \le E \le \gamma_{k+1}$, and write $\hat k = \min(k, N - k + 1)$.

**Definition (Bourgade–Yau, Definition 5.1).** The ensemble **satisfies the level repulsion estimate at the energy $E$** if there is an $\alpha_0 > 0$ such that for every $\alpha \in (0, \alpha_0)$ there are a $\kappa = \kappa(\alpha) > 0$ and an $N_0 = N_0(\alpha)$ with

$$
\mathbb{P}\Bigl(\bigl|\bigl\{j : \lambda_j \in [E - N^{-2/3-\alpha}\hat k^{-1/3},\, E + N^{-2/3-\alpha}\hat k^{-1/3}]\bigr\}\bigr| \ge 2\Bigr) \le N^{-\alpha-\kappa}
$$

for every $N \ge N_0$ at which such an index $k$ exists. For a set $\mathcal{K}$ of indices, the ensemble **satisfies the level repulsion estimate on $\mathcal{K}$** if the above holds, with $\alpha_0$, $\kappa$ and $N_0$ not depending on the energy, at every $E$ whose index $k(E, N)$ lies in $\mathcal{K}$; it **satisfies the level repulsion estimate uniformly** if it satisfies it on $\llbracket 1, N - 1\rrbracket$, that is at every energy in $[\gamma_1, \gamma_N]$ with constants not depending on the energy.

The source writes the uniform version as holding "for any energy $E \in (-2, 2)$" and says no more about the constants. They are taken here not to depend on the energy, because the source's own use of the estimate does: it reports the estimate proved "near the edge (more precisely for $0 \le \hat k \le N^{1/4}$)", a regime of energies that move with $N$, about which a reading with per-energy constants says nothing. The source writes the index condition with $k \in \llbracket 1, N\rrbracket$, where $\gamma_{N+1}$ does not occur; the condition selects $k \le N - 1$, and an energy below $\gamma_1$ or above $\gamma_N$ admits no such $k$, so the estimate says nothing there. The source's $\delta$ for the gain is written $\kappa$ here, to keep $\delta$ for the parameter of the index region $\mathbb{T}_N$.

The window $N^{-2/3-\alpha}\hat k^{-1/3}$ is $N^{-\alpha}$ times the typical spacing $N^{-2/3}\hat k^{-1/3}$ at $E$, so the expected number of eigenvalues in it is of order $N^{-\alpha}$, and that first-moment bound already bounds the probability of finding even one. What the estimate adds is the factor $N^{-\kappa}$: the probability of finding two is smaller than that bound, so eigenvalues do not sit at distances far below the local spacing. The estimate is a hypothesis of the [eigenvector comparison theorem](eigenvector-comparison-theorem.md), required there of one of the two ensembles only.

## Remarks

The source's claims beyond the statement above. Of where the estimate is available, its Section 5 says: "such level repulsion estimates for generalized Wigner matrices was proved near the edge (more precisely for $0 \le \hat k \le N^{1/4}$) [BouErdYau2013, Theorem 2.7] and in the bulk [ErdYau2012] via the universality of gap statistics. In the intermediate regime, the level repulsion in this sense has not been worked out although it is clear that the techniques developed in these papers can be adapted to prove such results."

No page of this graph states either of those two results. The source's bibliography gives [ErdYau2012] as "Erdős, L.; Yau, H.-T., Universality of local spectral statistics of random matrices, Bull. Amer. Math. Soc. (N.S.) 49 (2012), no. 3, 377–414", a survey, and [BouErdYau2013] as "Bourgade, P.; Erdős, L.; Yau, H.-T., Edge universality for generalized Wigner matrices, Communications in Mathematical Physics 332 (2014), issue 1, 261–353", whose locator "Theorem 2.7" does not correspond to a statement of this kind in the edition of that paper read here, where the level repulsion estimates proved are for local equilibrium measures rather than for the eigenvalues of a generalized Wigner matrix in the form above.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

None.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 5, Definition 5.1 and the paragraph following it, quoted above.
- P. Bourgade, L. Erdős and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), the work the source credits for the estimate near the edge, cited by its published title; the source's bibliography gives it the title *Edge universality for generalized Wigner matrices* at the same volume and pages. No locator is given: the source's "Theorem 2.7" does not number a statement of this kind in the edition read here.
- L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, Bull. Amer. Math. Soc. (N.S.) 49 (2012), no. 3, 377–414, [DOI](https://doi.org/10.1090/S0273-0979-2012-01372-1), the work the source credits for the estimate in the bulk, through the universality of gap statistics; the bibliography entry quoted above identifies it, and it is a survey.
