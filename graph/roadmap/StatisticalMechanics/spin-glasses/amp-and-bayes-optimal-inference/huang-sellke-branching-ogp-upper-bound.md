# Huang–Sellke branching-OGP upper bound

A *correlation function* is a map $\chi:[0,1]\to[0,1]$ that is either strictly increasing or constant and satisfies

$$
\chi(r)\le(1-r)\chi(0)+r\chi(1).
$$

Fix a depth $D$ and branching numbers $k_1,\ldots,k_D$. For $0\le d\le D$, let the depth-$d$ vertices be the tuples $(u_1,\ldots,u_d)$ with $1\le u_j\le k_j$, with each non-root vertex joined to its prefix. The depth-$D$ vertices are the leaves. Write $u\wedge v$ for the depth of the least common ancestor of two leaves and $K=\prod_{d=1}^Dk_d$ for the number of leaves. Choose

$$
0=p_0\le p_1\le\cdots\le p_D=1,
\qquad
0\le q_0<q_1<\cdots<q_D=1.
$$

For every non-root tree vertex $w$, take independent centered Hamiltonians $\widetilde H_N^{[w]}$ with the mixed even $p$-spin law. For a leaf $u$, define the jointly Gaussian hierarchical family

$$
H_N^{(u)}(\sigma)
=h\sum_i\sigma_i+
\sum_{d=1}^D\sqrt{p_d-p_{d-1}}\,
\widetilde H_N^{[(u_1,\ldots,u_d)]}(\sigma).
$$

Thus $H_N^{(u)}$ and $H_N^{(v)}$ are $p_{u\wedge v}$-correlated, with the full joint law fixed by this tree construction. The sequences are *$\chi$-aligned* when, for every $d$, $\chi(p_d)=q_d$ if $q_d\le\chi(1)$ and $p_d=1$ if $q_d>\chi(1)$. Let

$$
Q_{u,v}=q_{u\wedge v}.
$$

For $m\in\mathbb R^N$ with $\|m\|_N^2=q_0$ and $\eta>0$, let $\mathcal Q^{\mathrm{Sp}}(Q,m,\eta)$ be the $K$-tuples $(\sigma(u))_u\in S_N^K$ satisfying

$$
\max_u|R(\sigma(u),m)-q_0|\le\eta,
\qquad
\max_{u,v}|R(\sigma(u),\sigma(v))-Q_{u,v}|\le\eta,
$$

and define $\mathcal Q^{\mathrm{Is}}$ in the same way with $\Sigma_N^K$, requiring $m\in C_N$ in the Ising case. Use $\sup\varnothing=-\infty$ if the constraints are infeasible.

For every mixed even model $(\xi,h)$ and every $\varepsilon>0$, there are constants $\eta_0\in(0,1)$ and $N_0,K_0>0$, depending only on $(\xi,h,\varepsilon)$, with the following property. For every $N\ge N_0$, every continuous correlation function $\chi$ with $\chi(0)<1$, and every $m$ with $\|m\|_N^2=\chi(0)$ (and $m\in C_N$ for Ising), there are $D$, branching numbers, $\chi$-aligned sequences, and $\eta\ge\eta_0$ with $K\le K_0$ such that

$$
\frac1N\,
\mathbb E\sup_{\boldsymbol\sigma\in\mathcal Q(Q,m,\eta)}
\sum_u H_N^{(u)}(\sigma(u))
\le
K\bigl(\operatorname{ALG}+\varepsilon\bigr).
$$

Here $\mathcal Q$ and $\operatorname{ALG}$ mean the spherical or Ising versions consistently.

## Depends on

- [Mixed even p-spin Hamiltonians and correlated copies](mixed-even-p-spin-hamiltonians-and-correlated-copies.md): the mixed model and normalized overlap
- [Extended Parisi algorithmic thresholds for mixed even p-spin models](extended-parisi-algorithmic-thresholds.md): the spherical and Ising values $\operatorname{ALG}$

## Proof depends on

- [Ruelle probability cascades](../spherical-parisi-and-cavity-bridge/ruelle-probability-cascades.md): the cascade used in the many-replica Guerra interpolation

## Expansion

Break into the proof of Proposition 3.2 in the source: (1) the many-replica Guerra upper bound, Proposition 4.1 and Lemma 4.2, using Ruelle probability cascades as in Panchenko 2013, Theorem 2.9; (2) the spherical free-energy estimate of Proposition 5.2, the spherical integral bound from Talagrand 2006, Lemma 3.1, its zero-temperature form in Proposition 5.1, and the completion in §5.3 that chooses the tree so $\kappa\zeta$ approximates a near-minimizer; (3) the Ising Guerra bound of Proposition 6.1, the multidimensional Parisi PDE and its comparison with scalar Parisi PDEs in §§6.1.1–6.2, using the Auffinger–Chen stochastic-control representation, El Alaoui–Montanari–Sellke 2021, Jagannath–Tobasco 2016, Lemma 13, and Chen–Panchenko–Subag 2018, §8; and (4) the Ising zero-temperature argument of §6.3.

## Sources

- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", arXiv:2110.07847v2, §3.1, Eq. (3.2), §3.2, and Proposition 3.2, pp. 15–17, [arXiv:2110.07847](https://arxiv.org/abs/2110.07847); published in *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
