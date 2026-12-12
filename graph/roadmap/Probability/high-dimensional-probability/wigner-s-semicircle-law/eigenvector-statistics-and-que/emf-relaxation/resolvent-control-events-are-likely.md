# The resolvent control events are overwhelmingly likely

For a generalized Wigner initial matrix, the initial data and eigenvalue paths on which the local laws hold along the flow carry all but polynomially small probability, at every power.

**Lemma.** Let $H(0)$ be a generalized Wigner matrix of size $N$ and let $H(t)$ solve matrix Dyson Brownian motion from it. For all $\omega > \xi > 0$ and all $\nu, D > 0$ there is $N_0$ such that for every $N \ge N_0$,

$$
\inf_{\mathbf{q}} \mathbb{P}\bigl( A(\mathbf{q}, \omega, \xi, \nu, N) \bigr) > 1 - N^{-D},
$$

the infimum running over deterministic real unit vectors $\mathbf{q} \in \mathbb{R}^N$ and $A(\mathbf{q}, \omega, \xi, \nu, N)$ being the [resolvent control event](resolvent-control-events.md) of pairs of an initial matrix and an eigenvalue path on which the event $A_1(\mathbf{q}, \omega, \xi, N)$ has conditional probability greater than $1 - N^{-\nu}$.

## Depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Entrywise and averaged local semicircle law](../../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)

## Expansion

At a fixed time the two bounds of $A_1$ hold with probability $1 - N^{-C}$ for every $C$, by the isotropic and the averaged local semicircle law, which apply along the flow because a Gaussian-divisible generalized Wigner matrix is again one. A union bound over a polynomially fine grid of times and of spectral parameters, with the Lipschitz continuity in $z$ and in $t$ of the resolvent on the domain, extends this to all $t \in [0, 1]$ and all $z$ in the domain; Markov's inequality then turns it into the bound on $A$. A good expansion links a page for the local laws along the Dyson flow and one for the grid argument.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, Lemma 4.2 with its proof and equation (4.8).
