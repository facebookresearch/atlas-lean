# The resolvent control event contains rigidity and delocalization

The event on which the isotropic and averaged local laws hold along the flow contains the eigenvalue rigidity and eigenvector delocalization events, once the exponents are separated and $N$ is large.

**Lemma.** Fix $N \ge 2$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$, and let $A_1(\mathbf{q}, \omega, \xi, N)$, $A_2(\omega, N)$ and $A_3(\omega, N)$ be the [resolvent control events](resolvent-control-events.md). For $\omega > 2\xi > 0$ there is $N_0(\omega, \xi)$ such that for every $N \ge N_0$,

$$
A_1(\mathbf{q}, \omega, \xi, N) \subseteq A_2(\omega, N) \cap A_3(\omega, N).
$$

## Depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)

## Proof depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)

## Expansion

Rigidity follows from the averaged bound of $A_1$ by the usual Helffer–Sjöstrand argument, which turns control of the Stieltjes transform on the domain into control of the counting function and hence of the eigenvalue locations. Delocalization follows from the isotropic bound: for $\eta = N^{-1+\omega}$,

$$
\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2 \le \eta \operatorname{Im} \langle \mathbf{q}, G(\lambda_k(t) + i\eta)\mathbf{q}\rangle
\le N^{-1+\omega}\Bigl( \operatorname{Im} m + N^{\xi}\sqrt{\tfrac{\operatorname{Im} m}{N\eta}} + \tfrac{N^{\xi}}{N\eta} \Bigr),
$$

whose right side is below $N^{-1+\omega}$ once $\omega > 2\xi$ and $N$ is large. The source states the inclusion for $\omega > \xi$ and calls it standard, without the large-$N$ clause; a good expansion links a page for the Helffer–Sjöstrand step and one for the delocalization bound.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, equations (4.4), (4.5) and (4.6) with the remark after (4.6) that $A_1 \subset A_2 \cap A_3$ by standard arguments.
