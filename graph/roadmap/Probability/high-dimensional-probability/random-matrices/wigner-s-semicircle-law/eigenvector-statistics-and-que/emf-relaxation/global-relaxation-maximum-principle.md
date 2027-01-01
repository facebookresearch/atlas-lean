# Global relaxation of the eigenvector moment flow by the maximum principle

At time $t = N^{-1/4+\delta}$ the eigenvector moment flow is uniformly close to $1$: an $\ell^\infty$ maximum principle bounds its deviation by $C N^{n\omega+\varepsilon-2\delta}$ over all configurations.

**Theorem.** Let $\beta \in \{1, 2\}$ and $n \ge 1$, let $\omega > \xi > 0$ with $n\omega < 1/2$ and $\nu > 2$, and let $\delta \in (n\omega/2, 1/4]$. For every $\varepsilon > 0$ there are $C$ and $N_0$, depending on $\varepsilon, \omega, \xi, \delta, n$ and not on the vector below, such that the following holds for every $N \ge N_0$ and every deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $f$ solve the eigenvector moment flow with a generalized Wigner initial matrix $H(0)$ and eigenvalue path $\boldsymbol{\lambda}$, and suppose that $(H(0), \boldsymbol{\lambda})$ lies in the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ of the [resolvent control events](resolvent-control-events.md). Then at $t = N^{-1/4+\delta}$

$$
\sup_{\boldsymbol{\zeta} \in \Omega_n} \bigl| f_t(\boldsymbol{\zeta}) - 1 \bigr| \le C N^{n\omega+\varepsilon-2\delta}.
$$

The source states the theorem with its event $A$ defined through $A_1$ alone; its proof works on $A_1 \cap A_2 \cap A_3$, which on the event $A$ of this page has conditional probability above $1 - N^{-\nu}$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [The resolvent control events are overwhelmingly likely](resolvent-control-events-are-likely.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](../isotropic-eigenvector-delocalization.md)

## Expansion

Take a configuration where $f_s$ is largest and evaluate the parabolic equation $\partial_s f_s = \mathcal{B}(s) f_s$ there: every jump term is then nonpositive. For one particle the isotropic local semicircle law is an additive estimate: for $z = E + i\eta$ with $\eta \ge N^{-1+\omega}$ the resolvent average $\langle \mathbf{q}, \operatorname{Im} G(z)\mathbf{q}\rangle$ is $\operatorname{Im} m(z)$ up to a small error, $m$ being the Stieltjes transform of the semicircle law. Choose $\eta$ so that this error is small relative to $\operatorname{Im} m(z)$, which needs a larger scale near the spectral edges, and normalize only then; the local average of $f_s$ over the window is then $1 + O(N^{-c})$. This is not so for every $\eta \ge N^{-1+\omega}$: for $\omega < 1/3$ such a window about $\lambda_1$ can be narrower than the edge spacing, of order $N^{-2/3}$, and contain $\lambda_1$ alone, and at $s = 0$ its average is a single $N |\langle \mathbf{q}, \mathbf{u}_1 \rangle|^2$, which has fluctuations of order one. For $n$ particles averaging over the position of one particle leaves instead the moment of the other $n - 1$ particles, up to errors of the local law. For example, at $s = 0$ and at two distinct sites $f_0$ is $a_i a_j$ with $a_i = N |\langle \mathbf{q}, \mathbf{u}_i \rangle|^2$, and averaging over $j$ leaves $a_i$, which need not be close to $1$. That the lower moments are close to $1$ at later times is a separate induction on the number of particles. Together these give a contraction inequality for $\max_{\boldsymbol{\zeta}}(f_s(\boldsymbol{\zeta}) - 1)$, and in the same way for the minimum, whose integration to $t = N^{-1/4+\delta}$ is the stated bound. A complete expansion states the local averaging step, which turns resolvent averages of $\langle \mathbf{q}, \operatorname{Im} G(z)\mathbf{q}\rangle$ into averages of $f_s$, as a page of its own.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, Theorem 4.3 with its display (4.9), and its proof from the one-particle equation (4.11).
