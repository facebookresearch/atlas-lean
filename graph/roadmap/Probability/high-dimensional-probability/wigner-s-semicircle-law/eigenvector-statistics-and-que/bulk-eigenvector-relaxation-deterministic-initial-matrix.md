# Bulk eigenvector relaxation for a deterministic initial matrix

Let $M_N$ be a deterministic sequence of matrices and $\mathbf q=\mathbf q_N$ a sequence of unit vectors, let $\varepsilon>0$ be arbitrarily small and $t=N^{-1+\varepsilon}$, and let $(\boldsymbol\lambda,\mathbf u)$ evolve from $M_N$ by the Dyson flows. Suppose that for every $\omega>\xi>0$ and every $D>0$, for large enough $N$,

$$\mathbb P\bigl(A_1(\mathbf q,\omega,\xi,N)\mid M_N\bigr)>1-N^{-D},$$

with $A_1$ the isotropic local law event of [the bulk relaxation page](bulk-relaxation-of-the-moment-flow-at-optimal-time.md) and the probability taken over the matrix Dyson Brownian motion started at $M_N$. Then the bulk eigenvectors of $M_N+\sqrt t\,G^{(s)}_N$, with $G^{(s)}_N$ an independent matrix from the Gaussian orthogonal ensemble, are asymptotically normal: for every $\alpha>0$ and every polynomial $P$ in $m$ variables there is $c>0$ with

$$\sup_{I\subset[\![\alpha N,(1-\alpha)N]\!],\,|I|=m,\,|\mathbf q|=1}\bigl|\mathbb E\,P\bigl((N|\langle\mathbf q,\mathbf u_k\rangle|^2)_{k\in I}\bigr)-\mathbb E\,P\bigl((|\mathscr N_j|^2)_{j=1}^m\bigr)\bigr|\le N^{-c}.$$

This is the bulk relaxation of the moment flow with its finite-speed hypothesis discharged: the source obtains the estimate it assumes from finite speed of propagation, and then applies the bulk theorem.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Bulk relaxation of the eigenvector moment flow at optimal time](bulk-relaxation-of-the-moment-flow-at-optimal-time.md), for the event $A_1$

## Proof depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation-for-the-moment-flow.md), which gives the estimate the bulk theorem assumes, so that it may be assumed to hold.
- [Bulk relaxation of the eigenvector moment flow at optimal time](bulk-relaxation-of-the-moment-flow-at-optimal-time.md), applied once that estimate and the local law event are in force.

## Remarks

The source's claims beyond the statement above. Its hypothesis is stated for a deterministic sequence $M_N$ together with a sequence of unit vectors $\mathbf q=\mathbf q_N$, while the supremum in its conclusion ranges over every unit vector; the two readings differ, and this page keeps the source's wording. The source adds: "If moreover (7.1) holds for any given sequence $(q_N)_{N\ge1}$, then any bulk eigenvector of $M_N+\sqrt t G^{(s)}_N$ have asymptotically independent normal entries (the analogue of Corollary 1.3) and each eigenvector satisfy local quantum unique ergodicity (the analogue of Corollary 1.4)", and "Similar results hold for the Hermitian matrices $M_N+\sqrt t G^{(h)}_N$."

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7, Theorem 7.1 with (7.1) and (7.2), and its proof, which derives (7.17) from Lemma 6.2 and then applies Theorem 7.4. Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).
