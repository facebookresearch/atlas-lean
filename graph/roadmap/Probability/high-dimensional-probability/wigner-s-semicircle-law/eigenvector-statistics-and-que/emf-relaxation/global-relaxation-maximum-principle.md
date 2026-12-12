# Global relaxation of the eigenvector moment flow by the maximum principle

At time $t = N^{-1/4+\delta}$ the eigenvector moment flow is uniformly close to $1$: an $\ell^\infty$ maximum principle bounds its deviation by $C N^{n\omega+\varepsilon-2\delta}$ over all configurations.

**Theorem.** Let $N \ge 2$, $\beta \in \{1, 2\}$, $n \ge 1$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$ be given. Let $f$ solve the eigenvector moment flow with a generalized Wigner initial matrix $H(0)$ and eigenvalue path $\boldsymbol{\lambda}$, and suppose that $(H(0), \boldsymbol{\lambda})$ lies in the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ of the [resolvent control events](resolvent-control-events.md) for some $\nu > 2$ and some $\omega > \xi > 0$ with $n\omega < 1/2$. Let $t = N^{-1/4+\delta}$ with $\delta \in (n\omega/2, 1/4]$. Then for every $\varepsilon > 0$ and all large enough $N$,

$$
\sup_{\boldsymbol{\eta} \in \Omega_n} \bigl| f_t(\boldsymbol{\eta}) - 1 \bigr| \le C N^{n\omega+\varepsilon-2\delta},
$$

where $C$ depends on $\varepsilon, \omega, \delta, n$ and not on $\mathbf{q}$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [The resolvent control events are overwhelmingly likely](resolvent-control-events-are-likely.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](../isotropic-eigenvector-delocalization.md)

## Expansion

Take a configuration where $f_s$ is largest and evaluate the parabolic equation $\partial_s f_s = \mathcal{B}(s) f_s$ there: every jump term is then nonpositive, and the isotropic local semicircle law turns the local average of $f_s$ over the eigenvalues in a window $\eta \gg N^{-1}$ into $1 + O(N^{-c})$. Together these give a contraction inequality for $\max_{\boldsymbol{\eta}}(f_s(\boldsymbol{\eta}) - 1)$, whose integration to $t = N^{-1/4+\delta}$ is the stated bound; the case of $n$ particles follows the case of one particle by induction on the number of particles. A complete expansion states the local averaging step, which turns resolvent averages of $\langle \mathbf{q}, \operatorname{Im} G(z)\mathbf{q}\rangle$ into averages of $f_s$, as a page of its own.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, Theorem 4.3 with its display (4.9), and its proof from the one-particle equation (4.11).
