# The resolvent control events of the eigenvector moment flow

The relaxation estimates for the eigenvector moment flow hold on an event on which the isotropic local semicircle law and the averaged local law hold uniformly in time, and on the set of initial data and eigenvalue paths that make that event likely.

Fix $N \ge 2$, $\beta \in \{1, 2\}$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $H(t)$ solve matrix Dyson Brownian motion from an initial matrix $H(0)$, write $G(z) = (H(t) - z)^{-1}$ for its resolvent and $m$ for the Stieltjes transform of the semicircle law. For $\omega > 0$ put

$$
S(\omega, N) = \{ z = E + i\eta \in \mathbb{C} : |E| \le \omega^{-1},\ N^{-1+\omega} \le \eta \le \omega^{-1} \}.
$$

- For $\omega > \xi > 0$, the event $A_1(\mathbf{q}, \omega, \xi, N)$ holds when, for every $t \in [0, 1]$ and every $z = E + i\eta \in S(\omega, N)$,

    $$
    \bigl|\langle \mathbf{q}, G(z)\mathbf{q}\rangle - m(z)\bigr| < N^{\xi}\left(\sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta}\right),
    \qquad
    \left|\frac{1}{N}\operatorname{tr} G(z) - m(z)\right| < \frac{N^{\xi}}{N\eta}.
    $$

- The event $A_2(\omega, N)$ holds when the eigenvalues obey the rigidity bound

    $$
    |\lambda_k(t) - \gamma_k| < N^{-2/3+\omega}\,\hat{k}^{-1/3} \qquad \text{for all } t \in [0, 1] \text{ and } k \in [\![1, N]\!],
    $$

    where $\gamma_k$ is the $k$-th classical location of the semicircle law and $\hat{k} = \min(k, N+1-k)$, and the event $A_3(\omega, N)$ holds when $\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2 < N^{-1+\omega}$ for all $t \in [0, 1]$ and $k \in [\![1, N]\!]$. Both follow from $A_1$: $A_1(\mathbf{q}, \omega, \xi, N) \subseteq A_2(\omega, N) \cap A_3(\omega, N)$ when $\omega > \xi$.

- For $\nu > 0$, the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ is the set of pairs $(H(0), \boldsymbol{\lambda})$ of an initial matrix and an eigenvalue path whose conditional probability of $A_1(\mathbf{q}, \omega, \xi, N)$ exceeds $1 - N^{-\nu}$.

For a generalized Wigner initial matrix these events are overwhelmingly likely, which is the subject of [their own page](resolvent-control-events-are-likely.md).

## Depends on

- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Entrywise and averaged local semicircle law](../../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)

## Proof depends on

None.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, equations (4.1), (4.4), (4.5), (4.6) and (4.7), with the inclusion $A_1 \subseteq A_2 \cap A_3$ noted after (4.6).
