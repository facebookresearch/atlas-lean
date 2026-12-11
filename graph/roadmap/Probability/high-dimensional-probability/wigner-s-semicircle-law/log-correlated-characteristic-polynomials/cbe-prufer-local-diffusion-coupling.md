# Local diffusion coupling for circular beta-ensemble Prüfer phases

Fix $\beta>0$ and use the reversed orthogonal polynomials $\Phi_k^*$ from the circular $\beta$-ensemble's infinite Verblunsky recursion. Let $\mathcal F_q$ be the information in the first $q$ coefficients. For an arc parameter $k_1>1$, put

$$
k_1^+=k_1\exp((\log k_1)^{29/30}),\qquad n_1^+=\lfloor n/k_1^+\rfloor,
\qquad T_-=\log(k_1/k_1^+),\qquad T_+=\log k_1.
$$

Use the arcs $2\pi[(j-1)k_1/n,jk_1/n)$ of (1.13) for $1\le j\le\lceil n/k_1\rceil$, writing $\theta_j$ for their right endpoints and $d_{\mathbb T}$ for circular distance. For the truncation, use the representation $\gamma_j=\sqrt{E_j/(E_j+G_j)}\,e^{i\Theta_j}$ with independent $E_j\sim\operatorname{Exp}(1)$, $G_j\sim\operatorname{Gamma}(b_j^2,1)$, $\Theta_j$ uniform on the circle, and $b_j=\sqrt{\beta(j+1)/2}$. Let $H_j=\sum_{r=1}^j1/r$. The auxiliary complex Brownian motion $\mathfrak W$ in (2.3) has increments $\mathfrak W_{H_{j+1}}-\mathfrak W_{H_j}=\sqrt{2/(j+1)}\sqrt{E_j}e^{i\Theta_j}$. The source's truncation event $\mathcal T_M$ in (2.8) controls, for $j>M$, $\sup_{t\in[H_j,H_{j+1}]}|\mathfrak W_t-\mathfrak W_{H_j}|^2\le4\log(j)/j$ and $|\sqrt{G_j}-b_j|\le4\sqrt{\log j}$, with the gamma cutoff adjusted as in §2.2. Let $k(t)$ be the source's logarithmic time interpolation between $n_1^+$ at $T_-$ and $n$ at $T_+$, rounded to evaluate the polynomial index.

For every $C>0$ there is $\delta_0>0$ such that for $0<\delta<\delta_0$ and all sufficiently large $n$ relative to $k_1$, one can couple the recursion with standard complex Brownian motions $\mathfrak W^j$ so that the strong solutions with common noise in the spatial parameter $u$,

$$
d\mathfrak L_t^j(u)=i(u/k_1)e^t\,dt+\sqrt{4/\beta}\,e^{i\operatorname{Im}\mathfrak L_t^j(u)}\,d\mathfrak W_t^j,
\qquad
\mathfrak L_{T_-}^j(u)=-2\log\Phi_{n_1^+}^*(e^{i(\theta_j+u/n)})+i(u/k_1)e^{T_-},
$$

satisfy, for each $j$, almost surely,

$$
\sup_{|u|\le n^{8\delta}}\mathbb P\!\left(
\mathcal T_{n_1^+}\cap\left\{\sup_{T_-\le t\le T_+}
\left|\mathfrak L_t^j(u)-i(u/k_1)e^t+2\log\Phi_{k(t)}^*(e^{i(\theta_j+u/n)})\right|>n^{-\delta}\right\}\,\middle|\,\mathcal F_{n_1^+}\right)\le n^{-C}.
$$

For each $j$, the Brownian motions indexed by $i$ with $d_{\mathbb T}(\theta_i,\theta_j)\le n^{-1+8\delta}$ and those with $d_{\mathbb T}(\theta_i,\theta_j)\ge4n^{-1+8\delta}$ generate conditionally independent sigma-algebras given $\mathcal F_{n_1^+}$. No joint independence of all the arcs is asserted.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Proof depends on

The coupling prerequisites from §§5–7 are identified below.

## Expansion

State the coefficient event (2.8), the Brownian coupling estimates of §5 and their comparison to the varying and flat initial phases in §§6–7. Separate the construction of the noise family from the conditional uniform approximation and the spatial separation statement.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Section 1.3, equations (1.13) and (1.18), pp. 5–6, gives the arcs and scale. Section 2.4, equations (2.42)–(2.43) and Proposition 2.12, pp. 31–32, gives the diffusion, error bound and conditional separation. Section 5 proves the coupling. The relation to the complex stochastic sine equation is discussed in Remark 1.9, p. 7.
