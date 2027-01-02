# The jump rates of the eigenvector moment flow decay quadratically

For a generalized Wigner matrix, the jump rates of the eigenvector moment flow between sites far apart are at most of order $N$ over the squared index distance, uniformly in time, with overwhelming probability.

**Lemma.** Let $H(0)$ be a generalized Wigner matrix and let $c_{jk}(s) = (N(\lambda_j(s) - \lambda_k(s))^2)^{-1}$ be the rates of the [eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md) along the flow of the [resolvent control events](resolvent-control-events.md). For every $\kappa > 0$ and every $D > 0$ there is $C$ such that, with probability at least $1 - N^{-D}$,

$$
c_{jk}(s) \le \frac{C N}{(j - k)^2} \qquad \text{for all } |j - k| > N^{\kappa} \text{ and all } s \in [0, 1].
$$

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Classical semicircle eigenvalue locations](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Remarks

The source's claims beyond the statement above. Section 6.1 of the source, after its equation (6.1), gives the bound for a generalized Wigner matrix and every $\xi > 0$ with the higher probability $1 - e^{-c(\log N)^2}$, for some $c > 0$, and cites for it its reference [19], L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), which assumes subexponential decay of the matrix entries.

## Expansion

The bound is the level repulsion of the classical locations: $|\gamma_j - \gamma_k| \gtrsim |j - k|/N$ away from the edge, and rigidity transfers it to the eigenvalues once $|j - k|$ exceeds the scale $N^{\kappa}$, uniformly in $s \in [0, 1]$ by a union bound over a fine grid of times. A good expansion links a page for the quantile spacing and one for the uniformity in time.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, equation (6.1) with the sentence after it, reported under Remarks.
