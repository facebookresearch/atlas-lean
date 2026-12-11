# Local laws for Coulomb gases at any temperature

For a Coulomb gas in dimension $d\ge2$ and at inverse temperature $\beta>0$, Armstrong and Serfaty bound exponential moments of local energy, point discrepancy, linear statistics, and short distances between particles. The laws concern cubes contained in the bulk and above an explicit temperature-dependent scale in blown-up coordinates.

Let $N\ge 1$ be the number of particles and let $g(x)=-\log|x|$ in $d=2$ and $g(x)=|x|^{2-d}$ in $d\ge3$. Use the [canonical Gibbs law](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md) in the normalization (1.1)–(1.3) of the source: the density relative to Lebesgue measure is proportional to $\exp(-\beta N^{2/d-1}H_N)$, where

$$
H_N(x_1,\dots,x_N)=\frac12\sum_{i\ne j}g(x_i-x_j)+N\sum_{i=1}^N V(x_i).
$$

Write $\mathbb E_{N,\beta}$ for expectation under this law. Set $\theta=\beta N^{2/d}$ and assume $\int_{\mathbb R^d}\exp(-\min(1,\theta)V(x))\,dx<\infty$ and $V(x)+g(x)\to+\infty$ as $|x|\to\infty$. The thermal equilibrium density $\mu_\theta$ minimizes

$$
\mathcal E_\theta(\nu)=\frac12\iint g(x-y)\,d\nu(x)d\nu(y)+\int V\,d\nu+\frac1\theta\int f(x)\log f(x)\,dx
$$

among probability densities $f$ with law $d\nu=f\,dx$, taking $0\log 0=0$. The blown-up points are $x_i'=N^{1/d}x_i$ and the blown-up background measure $\mu$ has density $\mu_\theta(N^{-1/d}x)$ and total mass $N$. Let $0<m\le\mu\le\Lambda$ on a set $\Sigma$ (the inequalities are for the density). In dimension $2$, take $N>1$ and impose the three assumptions (1.11)–(1.13): for some $C_1,C_2>0$,

$$
\mu(\Sigma^c)\le\frac{C_1N}{\log N},\qquad
\iint_{\mathbb R^2\times\mathbb R^2}g(x-y)\,d\mu(x)d\mu(y)\ge-C_2N^2\log N,\qquad
\int_{\mathbb R^2}\log|z|\,d\mu(z)<\infty.
$$

Put $\chi(\beta)=1+\max(-\log\beta,0)$ in $d=2$ and $\chi(\beta)=1$ in $d\ge3$. There is a constant $C>0$ depending only on $d,m,\Lambda$ and, in dimension $2$, $C_1,C_2$, with the following conclusions. Put $\rho_\beta=C\max(1,\beta^{-1/2}\chi(\beta)^{1/2},u_d)$, where $u_d=\beta^{1/(d-2)-1}$ for $d\ge5$ and $u_d=0$ for $d<5$. Let $\Omega=\square_R(x)$ be a cube of side $R\ge\rho_\beta$ contained in $\Sigma$, satisfying

$$
\operatorname{dist}(\Omega,\partial\Sigma)\ge C\max\left(
N^{1/d}\left(\frac{N^{1/d}}{\max(1,\beta^{-1/2}\chi(\beta)^{1/2})}\right)^{-2/3},\ N^{1/(d+2)}\right).
$$

Write $\Delta=\sum_{i=1}^N\delta_{x_i'}-\mu$ for the point measure minus the background, and $D=\Delta(\Omega)$ for its mass in the cube. Write $\mathsf F^\Omega$ for the *localized*, truncated next-order electric energy in (2.21)–(2.24), with ambient set $U=\mathbb R^d$ and localization set $\Omega$.

1. **Energy (1.17):** $\log\mathbb E_{N,\beta}\exp(\tfrac12\beta\mathsf F^\Omega)\le C\beta\chi(\beta)R^d$.
2. **Fluctuations (1.18)–(1.19):** $\log\mathbb E_{N,\beta}\exp\bigl((\beta/C)R^{2(1-d)}\rho_\beta^{d-1}D^2\bigr)\le C\beta\chi(\beta)\rho_\beta^d$, and $\log\mathbb E_{N,\beta}\exp\bigl((\beta/C)D^2 R^{2-d}\min(1,|D|/R^d)\bigr)\le C\beta\chi(\beta)R^d$.
3. **Linear statistics (1.20):** for every $1$-Lipschitz $\varphi$ supported in $\Omega$, $\log\mathbb E_{N,\beta}\exp\bigl(\frac{\beta}{CR^d}(\int\varphi\,d\Delta)^2\bigr)\le C\beta\chi(\beta)R^d\|\nabla\varphi\|_{L^\infty}^2$.
4. **Minimal distance (1.21):** for a point $x_i'$ in the bulk subject to the same interior restriction, applied to the cube of side $\rho_\beta$ about that point, put $r_i=\min(1/4,\min_{j\ne i}|x_i'-x_j'|)$, with the empty inner minimum equal to $+\infty$. The minimal-distance estimate of Theorem 1 at such a point is $\log\mathbb E_{N,\beta}\exp(\tfrac\beta2g(r_i))\le C\beta\chi(\beta)\rho_\beta^d$. Here $g(r_i)$ is the radial interaction at distance $r_i$.

## Remarks

The source's claims beyond the statement above. Armstrong and Serfaty (2021), p. 7: “(1.18) provides a bound on the variance of the number of points in $\square_R$ by $C\rho_\beta R^{2(d-1)}$.” On the minimal length scale, p. 8: “We believe that the lengthscale $\max(1,\beta^{-1/2}\chi(\beta)^{1/2})$ is optimal in all dimension (or optimal up to the logarithmic correction in dimension $d=2$).”

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

The thermal equilibrium density and the localized energy in (2.21)–(2.24) still need their own definitions; the latter is not the global energy on the linked splitting page.

## Proof depends on

The thermal splitting, the local Neumann and Dirichlet energies, screening, the multiscale bound of Proposition 5.1, and the energy-to-discrepancy and distance estimates.

## Expansion

Link the thermal equilibrium measure and its Euler–Lagrange equation (1.6)–(1.7), (2.1); the splitting (2.3) and truncated electric representation (Lemmas 2.1–2.2); the localized energy and its Dirichlet counterpart (2.21)–(2.27); the sub- and superadditivity and screening estimates (Lemma 3.5, Propositions 3.8 and 4.1, Corollary 4.3); the bootstrap bound (5.4) and Corollary 5.2; and the local distance and test-function estimates (B.7), (B.15). State explicitly the spatial localization for the last bound when extracting it as a separate result.

## Sources

- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, Ann. Probab. 49 (2021), 46–121, [DOI](https://doi.org/10.1214/20-AOP1445); read in [arXiv:1906.09848v3](https://arxiv.org/abs/1906.09848v3), (1.1)–(1.7), pp. 1–3, (1.9)–(1.14), pp. 4–5, Theorem 1, (1.15)–(1.21), pp. 5–6, and its remarks, pp. 7–8. The explicit interior-cube condition is in Proposition 5.1, p. 40, and its use at side $\rho_\beta$ is in the proof of (1.21), §5.1, p. 44, with Lemma B.2, (B.7). The local energy is (2.21)–(2.24), pp. 18–19.
- S. Armstrong and S. Serfaty, *Thermal approximation of the equilibrium measure and obstacle problem*, Ann. Fac. Sci. Toulouse Math. 31 (2022), 1085–1110, [published text](https://www.numdam.org/item/10.5802/afst.1714.pdf), §2, Lemma 2.1, for the separate thermal minimization setting and its hypotheses.
