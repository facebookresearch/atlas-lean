# Dyadic convergence of the real OPUC derivative measures

Fix $\beta>0$. Let $(\gamma_j)_{j\geq 0}$ be independent rotation-invariant complex variables with $|\gamma_j|^2\sim\operatorname{Beta}(1,\beta(j+1)/2)$; the density of this beta law at $t\in(0,1)$ is $a(1-t)^{a-1}$ with $a=\beta(j+1)/2$. Define polynomials $\Phi_j$ and $\Phi_j^*$ by $\Phi_0=\Phi_0^*=1$ and the Szegő recursion

$$
\Phi_{j+1}(z)=z\Phi_j(z)-\overline{\gamma_j}\,\Phi_j^*(z),\qquad \Phi_{j+1}^*(z)=\Phi_j^*(z)-\gamma_j z\Phi_j(z)
$$

for $z\in\mathbb C$. The star denotes the reversed polynomial. Almost surely, each $\Phi_j^*$ has no zero on the unit circle $\mathbb T=\{z\in\mathbb C:|z|=1\}$. In the real case of the Prüfer field, set $\varphi_j(\theta)=2\log|\Phi_j^*(e^{i\theta})|$ for real $\theta$. For integers $k\geq 1$, define the measure $\mathscr D_k$ on $\mathbb T$ by its density in the angular coordinate $0\leq\theta<2\pi$:

$$
\mathscr D_k(d\theta)=\frac{1}{2\pi}\exp\!\left(\sqrt{\beta/2}\,\varphi_k(\theta)-\log k\right)\left(\sqrt 2\log k-\sqrt{\beta/4}\,\varphi_k(\theta)\right)_+\,d\theta,
$$

where $x_+=\max(x,0)$ and $d\theta$ is Lebesgue measure. Write $\mathscr B_k=\mathscr D_k(\mathbb T)$. There is a random finite nonatomic nonnegative Borel measure $\mathscr D_\infty$ such that, almost surely,

$$
\mathscr D_{2^r}\rightharpoonup\mathscr D_\infty,\qquad \mathscr B_{2^r}\longrightarrow\mathscr B_\infty(\beta):=\mathscr D_\infty(\mathbb T)
$$

as the integer $r\to\infty$. Here weak convergence means convergence against every real continuous function on $\mathbb T$ on the same event of probability one. Total mass convergence is the test against the constant function $1$. The dyadic masses are not themselves a martingale, and the convergence assertion alone does not assert strict positivity of the limit.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Proof depends on

- The normalized critical martingale and truncation comparisons in Lemmas 9.2, 9.4 and 9.5, which yield (9.6). The nonatomicity argument uses the Gaussian approximation in Lemma 2.19 and the one- and two-ray bounds in Lemmas B.2, B.4 and B.5; see (9.7)–(9.8).

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the C$\beta$E ensemble*, Forum of Mathematics, Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129), (1.5), (1.10)–(1.11), the dyadic convergence assertion of Theorem 1.6 for the real field, and its proof in §9.
