# Bulk eigenvector relaxation for a deterministic initial matrix

Let $M_N$ be a deterministic sequence of matrices and $\mathbf q=\mathbf q_N$ a sequence of unit vectors, let $\varepsilon>0$ be arbitrarily small and $t=N^{-1+\varepsilon}$, and let the eigenvalues evolve from $M_N$ by the Dyson flow. Suppose that for every $\omega>\xi>0$ and every $D>0$, for large enough $N$,

$$\mathbb P\bigl(A_1(\mathbf q,\omega,\xi,N)\mid M_N\bigr)\ge1-N^{-D},$$

with $A_1$ the isotropic local law event of [the bulk relaxation page](bulk-relaxation-of-the-moment-flow-at-optimal-time.md) and the probability taken over the matrix Dyson Brownian motion started at $M_N$. Then the bulk eigenvectors of $M_N+\sqrt t\,G^{(s)}_N$ are asymptotically normal along that sequence, where $G^{(s)}_N$ is an independent matrix from the Gaussian orthogonal ensemble normalized so that its limiting spectral measure is supported on $(-2,2)$, that is with off-diagonal variance $1/N$, and $\mathbf u=(\mathbf u_1,\dots,\mathbf u_N)$ is an eigenbasis of $M_N+\sqrt t\,G^{(s)}_N$, ordered by increasing eigenvalue: for every $\alpha>0$ and every polynomial $P$ in $p$ variables there is $c>0$ such that, for all large enough $N$,

$$\sup_{I\subset[\![\alpha N,(1-\alpha)N]\!],\,|I|=p}\bigl|\mathbb E\,P\bigl((N|\langle\mathbf q,\mathbf u_k\rangle|^2)_{k\in I}\bigr)-\mathbb E\,P\bigl((|\mathscr N_j|^2)_{j=1}^p\bigr)\bigr|\le N^{-c},$$

the $\mathscr N_j$ being independent standard Gaussians.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Bulk relaxation of the eigenvector moment flow at optimal time](bulk-relaxation-of-the-moment-flow-at-optimal-time.md), for the event $A_1$

## Proof depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation-for-the-moment-flow.md), which gives the estimate the bulk theorem assumes, so that it may be assumed to hold.
- [Bulk relaxation of the eigenvector moment flow at optimal time](bulk-relaxation-of-the-moment-flow-at-optimal-time.md), applied once that estimate and the local law event are in force.
- The rigidity of the eigenvalue path, which the source draws from the local law event $A_1$ by the inclusion $A_1\subset A_2\cap A_3$ (§4, after (4.6)), where $A_2$ is the event that $|\lambda_k(s)-\gamma_k|<N^{-2/3+\omega}\hat k^{-1/3}$ and $A_3$ the event that $\langle\mathbf q,\mathbf u_k(s)\rangle^2<N^{-1+\omega}$, both for all $s\in[0,1]$ and all $k\in[\![1,N]\!]$; the finite-speed lemma needs it.

## Remarks

The source's claims beyond the statement above, both from the statement of Theorem 7.1 (§7.1), its last two paragraphs. "If moreover (7.1) holds for any given sequence $(q_N)_{N\ge1}$, then any bulk eigenvector of $M_N+\sqrt t G^{(s)}_N$ have asymptotically independent normal entries (the analogue of Corollary 1.3) and each eigenvector satisfy local quantum unique ergodicity (the analogue of Corollary 1.4)", and "Similar results hold for the Hermitian matrices $M_N+\sqrt t G^{(h)}_N$."

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7, Theorem 7.1 with (7.1) and (7.2), and its proof, which derives (7.17) from Lemma 6.2 and then applies Theorem 7.4. Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).
