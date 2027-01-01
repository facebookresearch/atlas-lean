# Local diffusion coupling for circular beta-ensemble Prüfer phases

Fix $\beta>0$ and use the reversed orthogonal polynomials $\Phi_k^*$ from the circular $\beta$-ensemble's infinite Verblunsky recursion. Let $\mathcal F_q$ be the information in the first $q$ coefficients. For an arc parameter $k_1>1$, put

$$
k_1^+=k_1\exp((\log k_1)^{29/30}),\qquad n_1^+=\lfloor n/k_1^+\rfloor,
\qquad T_-=\log(k_1/k_1^+),\qquad T_+=\log k_1.
$$

Use the arcs $2\pi[(j-1)k_1/n,jk_1/n)$ of (1.13) for $1\le j\le\lceil n/k_1\rceil$, writing $\theta_j$ for their right endpoints and $d_{\mathbb T}$ for circular distance. Use the normalized recursive logarithm of (1.8): start at $\log\Phi_0^*=0$ and add the principal logarithm of $1-\gamma_j e^{i\Psi_j(\theta)}$ at step $j$. Let $k(t)$ be the log-linear time interpolation between $n_1^+$ at $T_-$ and $n$ at $T_+$, using the polynomial index at the corresponding integer step.

For the truncation, use $\gamma_j=\sqrt{E_j/(E_j+G_j)}\,e^{i\Theta_j}$ with jointly independent $E_j\sim\operatorname{Exp}(1)$, $G_j\sim\operatorname{Gamma}(b_j^2,1)$ (rate one), and $\Theta_j$ uniform on the circle, for $b_j=\sqrt{\beta(j+1)/2}$. Let $H_j=\sum_{r=1}^j1/r$. The auxiliary complex Brownian motion $\mathfrak W$ has increments $\mathfrak W_{H_{j+1}}-\mathfrak W_{H_j}=\sqrt{2/(j+1)}\sqrt{E_j}e^{i\Theta_j}$. Here and for the coupled motions below, the real and imaginary coordinates are independent standard real Brownian motions, so the sum of their quadratic variations over time $t$ is $2t$.

Use the centered truncation event $\mathcal T_M$ of §2.2. It is the intersection, over all integers $j>M$, of the bounds

$$
\sup_{t\in[H_j,H_{j+1}]}|\mathfrak W_t-\mathfrak W_{H_j}|^2\le\frac{4\log j}{j},\qquad
|\sqrt{G_j}-b_j|\le4\sqrt{\log j},
$$

with the gamma cutoffs adjusted as specified following (2.8): for $j>M$ they are chosen so that $\mathbb E[(G_j-b_j^2)\mathbf1_{\mathcal T_M}]=0$ and $\mathbb P(\mathcal T_M)\to1$ as $M\to\infty$.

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

State the coefficient event (2.8), the Brownian coupling estimates of §5 and their comparison to the varying and flat initial phases in §§6–7. Separate the construction of the noise family from the conditional uniform approximation and the spatial separation statement. State and link strong existence and pathwise uniqueness for the stochastic differential equation (2.43), p. 31, which the paper solves as a (strong) solution on $[T_-,T_+]$ for every $u$, from the initial condition above and the same Brownian motion $\mathfrak W^j$. The page [Strong solutions of SDEs with Lipschitz coefficients](../../../../stochastic-calculus/sde-lipschitz-exists-unique.md) states only the case of a real equation with time-independent coefficients.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Section 1.3, equations (1.13) and (1.18), pp. 5–6, gives the arcs and scale. Equation (1.8), p. 4, fixes the recursive logarithm; (2.1)–(2.4), p. 19, give the coefficients and Brownian normalization; (2.8) and the paragraph after it, p. 20, give the centered truncation. Section 2.4, equations (2.42)–(2.43) and Proposition 2.12, pp. 31–32, gives the diffusion, error bound and conditional separation. Section 5 proves the coupling; §5.5, pp. 78–79, specifies the time change. The relation to the complex stochastic sine equation is discussed in Remark 1.9, p. 7.
