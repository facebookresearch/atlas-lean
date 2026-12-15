# The resolvent control events are overwhelmingly likely

For a generalized Wigner initial matrix, the initial data and eigenvalue paths on which the local laws, rigidity and delocalization hold along the flow carry all but polynomially small probability, at every power.

**Lemma.** Let $H(0)$ be a generalized Wigner matrix of size $N$ with almost surely simple spectrum, and let $H(t)$ solve matrix Dyson Brownian motion from it, driven by a Brownian motion independent of $H(0)$. For all $\omega > \xi > 0$ and all $\nu, D > 0$ there is $N_0$ such that for every $N \ge N_0$,

$$
\inf_{\mathbf{q}} \mathbb{P}\bigl( A(\mathbf{q}, \omega, \xi, \nu, N) \bigr) > 1 - N^{-D},
$$

the infimum running over deterministic real unit vectors $\mathbf{q} \in \mathbb{R}^N$ and $A(\mathbf{q}, \omega, \xi, \nu, N)$ being the [resolvent control event](resolvent-control-events.md) of pairs of an initial matrix and an eigenvalue path whose path satisfies the rigidity event $A_2(\omega, N)$ and on which $A_1(\mathbf{q}, \omega, \xi, N) \cap A_3(\omega, N)$ has conditional probability greater than $1 - N^{-\nu}$. The source proves this for its event $A$ defined through $A_1$ alone; rigidity and delocalization add the rest.

## Depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Entrywise and averaged local semicircle law](../../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](../isotropic-eigenvector-delocalization.md)

## Expansion

At a fixed time the two bounds of $A_1$ hold with probability $1 - N^{-C}$ for every $C$, by the isotropic and the averaged local semicircle law, which apply along the flow because a Gaussian-divisible generalized Wigner matrix is again one. A union bound over a polynomially fine grid of times and of spectral parameters extends this to all $t \in [0, 1]$ and all $z$ in the domain. Between the grid points it uses the Lipschitz continuity of the resolvent in $z$ and in the matrix, with constant $\eta^{-2}$ in operator norm, and the Brownian modulus of continuity in $t$: for a large enough fixed $K$ and grid spacing $N^{-K}$, all increments of $\tilde H$ within one grid interval have operator norm at most $N^{-K/3}$, with probability $1 - O(N^{-C})$ for every $C$. Optimal rigidity and isotropic delocalization hold at each time with the same overwhelming probability, and extend to all $t \in [0, 1]$ by the same grid, where rigidity uses that each eigenvalue moves by at most the operator norm of the increment and, for delocalization, the bound $|\langle \mathbf{q}, \mathbf{u}_k(t)\rangle|^2 \le \eta \operatorname{Im}\langle \mathbf{q}, G(\lambda_k(t) + i\eta)\mathbf{q}\rangle$ at $\eta = N^{-1+\rho/2}$ with $\rho = \min(\omega, 1/2)$, on the event where rigidity and the isotropic law hold, the latter taken on the domain $S(\rho/4, N)$ with a local-law exponent below $\rho/4$, which holds with overwhelming probability like every exponent. Markov's inequality then turns these into the bound on $A$. A good expansion links a page for the local laws along the Dyson flow and one for the grid argument.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, Lemma 4.2 with its proof and equation (4.8).
