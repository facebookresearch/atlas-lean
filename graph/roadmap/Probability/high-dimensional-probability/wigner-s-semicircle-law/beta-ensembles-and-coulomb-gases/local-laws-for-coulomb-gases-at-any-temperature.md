# Local laws for Coulomb gases at any temperature

For a Coulomb gas in dimension $d\ge2$ and at inverse temperature $\beta>0$, Armstrong and Serfaty bound exponential moments of local energy, point discrepancy, and local linear statistics. The laws concern cubes contained in the bulk and above an explicit temperature-dependent scale in blown-up coordinates.

Let $N\ge 1$ be the number of particles, let $V:\mathbb R^d\to\mathbb R$ be a Borel confining potential, and put $g(x)=-\log|x|$ in $d=2$ and $g(x)=|x|^{2-d}$ in $d\ge3$ for $x\ne0$, with $g(0)=+\infty$. Use the Armstrong–Serfaty Gibbs law (1.1)–(1.4), with density $Z_{N,\beta}^{-1}\exp(-\beta N^{2/d-1}H_N)$ relative to Lebesgue measure on $(\mathbb R^d)^N$, where

$$
H_N(x_1,\dots,x_N)=\frac12\sum_{i\ne j}g(x_i-x_j)+N\sum_{i=1}^N V(x_i).
$$

Assume $0<Z_{N,\beta}<\infty$, where $Z_{N,\beta}=\int^-_{(\mathbb R^d)^N}\exp(-\beta N^{2/d-1}H_N)\,dx_1\cdots dx_N$ and $\int^-$ denotes the lower Lebesgue integral. Write $\mathbb E_{N,\beta}$ for expectation under this law. Set $\theta=\beta N^{2/d}$ and assume $\int^-_{\mathbb R^d}\exp(-\min(1,\theta)V(x))\,dx<\infty$ and $V(x)+g(x)\to+\infty$ as $|x|\to\infty$. Assume there exists a thermal equilibrium probability density $\mu_\theta$ attaining a finite minimum of

$$
\mathcal E_\theta(\nu)=\frac12\iint g(x-y)\,d\nu(x)d\nu(y)+\int V\,d\nu+\frac1\theta\int f(x)\log f(x)\,dx
$$

among probability densities $f$ with law $d\nu=f\,dx$ for which the interaction, field, and entropy integrals are all finite, taking $0\log 0=0$. Use $\mu_\theta$ for both the minimizing measure and its density. Assume this density is positive almost everywhere and that, for a real constant $c_\theta$, the thermal Euler–Lagrange equation holds at Lebesgue-almost every $x$:

$$
\int g(x-y)\,d\mu_\theta(y) + V(x) + \theta^{-1}\log\mu_\theta(x) = c_\theta.
$$

The blown-up points are $x_i'=N^{1/d}x_i$ and the blown-up background measure $\mu$ has density $\mu_\theta(N^{-1/d}x)$ and total mass $N$. Let $0<m\le\mu\le\Lambda$ in a measurable set $\Sigma$ (the inequalities are for the density). In dimension $2$, take $N>1$ and impose the three assumptions (1.11)–(1.13): for some $C_1,C_2>0$,

$$
\mu(\Sigma^c)\le\frac{C_1N}{\log N},\qquad
\iint_{\mathbb R^2\times\mathbb R^2}g(x-y)\,d\mu(x)d\mu(y)\ge-C_2N^2\log N,\qquad
\int_{\mathbb R^2}\log|z|\,d\mu(z)<\infty.
$$

Put $\chi(\beta)=1+\max(-\log\beta,0)$ in $d=2$ and $\chi(\beta)=1$ in $d\ge3$. There is a constant $C>0$ depending only on $d,m,\Lambda$ and, in dimension $2$, $C_1,C_2$, with the following conclusions. Put $\rho_\beta=C\max(1,\beta^{-1/2}\chi(\beta)^{1/2},u_d)$, where $u_d=\beta^{1/(d-2)-1}$ for $d\ge5$ and $u_d=0$ for $d<5$. Let $\Omega=\square_R(x)$ be a deterministic cube of side $R\ge\rho_\beta$ contained in $\Sigma$, satisfying

$$
\operatorname{dist}(\Omega,\partial\Sigma)\ge C\max\left(
N^{1/d}\left(\frac{N^{1/d}}{\max(1,\beta^{-1/2}\chi(\beta)^{1/2})}\right)^{-2/3},\ N^{1/(d+2)}\right).
$$

Write $\Delta=\sum_{i=1}^N\delta_{x_i'}-\mu$, where $\delta_{x_i'}$ is the unit point mass at $x_i'$, and write $D=\Delta(\Omega)$ for the number discrepancy in the cube. Write $\mathsf F^\Omega$ for the *localized*, truncated next-order electric energy in (2.21)–(2.24), with ambient set $U=\mathbb R^d$ and localization set $\Omega$.

1. **Energy (1.17):** $\log\mathbb E_{N,\beta}\exp(\tfrac12\beta\mathsf F^\Omega)\le C\beta\chi(\beta)R^d$.
2. **Fluctuations (1.18)–(1.19):** $\log\mathbb E_{N,\beta}\exp\bigl((\beta/C)R^{2(1-d)}\rho_\beta^{d-1}D^2\bigr)\le C\beta\chi(\beta)\rho_\beta^d$, and $\log\mathbb E_{N,\beta}\exp\bigl((\beta/C)D^2 R^{2-d}\min(1,|D|/R^d)\bigr)\le C\beta\chi(\beta)R^d$.
3. **Linear statistics (1.20):** for every $1$-Lipschitz $\varphi$ supported in $\Omega$, $\log\mathbb E_{N,\beta}\exp\bigl(\frac{\beta}{CR^d}(\int\varphi\,d\Delta)^2\bigr)\le C\beta\chi(\beta)R^d\|\nabla\varphi\|_{L^\infty}^2$.

## Remarks

When $2V$ satisfies the admissibility assumptions of the [canonical Gibbs measure for Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md), its density formula at the field $2V$ has the normalization above. The [global splitting and jellium energy](electric-energy-splitting-and-renormalized-energy.md) are distinct from the localized thermal energy $\mathsf F^\Omega$.

The source's claims beyond the statement above. Armstrong and Serfaty (2021), p. 7: “(1.18) provides a bound on the variance of the number of points in $\square_R$ by $C\rho_\beta R^{2(d-1)}$.” On the minimal length scale, p. 8: “We believe that the lengthscale $\max(1,\beta^{-1/2}\chi(\beta)^{1/2})$ is optimal in all dimension (or optimal up to the logarithmic correction in dimension $d=2$).”

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

The thermal equilibrium density and the localized energy in (2.21)–(2.24) still need their own definitions.

## Proof depends on

The thermal splitting, the local Neumann and Dirichlet energies, screening, the multiscale bound of Proposition 5.1, and the energy-to-discrepancy and test-function estimates.

## Expansion

Link the thermal equilibrium measure and its Euler–Lagrange equation (1.6)–(1.7), (2.1); the splitting (2.3) and truncated electric representation (Lemmas 2.1–2.2); the localized energy and its Dirichlet counterpart (2.21)–(2.27); the sub- and superadditivity and screening estimates (Lemma 3.5, Propositions 3.8 and 4.1, Corollary 4.3); the bootstrap bound (5.4) and Corollary 5.2; and the test-function estimate (B.15). For a separate extraction of (1.21), specify a measurable nearest-neighbor observable localized to a deterministic admissible domain. Identify its truncation convention and the coefficient in the exponential using §5.1, (5.4) at $R=\rho_\beta$ and the localized sum (B.7); neither the conditioning event nor an estimate for a randomly centered cube is part of the statement here.

## Sources

- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, Ann. Probab. 49 (2021), 46–121, [DOI](https://doi.org/10.1214/20-AOP1445); read in [arXiv:1906.09848v3](https://arxiv.org/abs/1906.09848v3), (1.1)–(1.7), pp. 1–3, (1.9)–(1.14), pp. 4–5, Theorem 1, (1.15)–(1.21), pp. 5–6, and its remarks, pp. 7–8. The explicit interior-cube condition is in Proposition 5.1, p. 40, and its use for (1.17)–(1.20) is in §5.1, p. 44. The same section refers to (5.4) and Lemma B.2, (B.7), for the separate nearest-neighbor extraction. §2.1, pp. 15–16, (2.1) and Lemma 2.1 (thermal equation and splitting); the local energy is (2.21)–(2.24), pp. 18–19.
- S. Armstrong and S. Serfaty, *Thermal approximation of the equilibrium measure and obstacle problem*, Ann. Fac. Sci. Toulouse Math. 31 (2022), 1085–1110, [published text](https://www.numdam.org/item/10.5802/afst.1714.pdf), (1.8) and (1.11), pp. 1087–1088, and §2, Lemmas 2.1–2.2 and (2.1)–(2.3), pp. 1092–1093, for the free energy, its finite minimum and the thermal Euler–Lagrange equation under the separate hypotheses (1.14)–(1.16). The local-law statement assumes the indicated finite-energy and thermal-equation properties rather than asserting existence under (1.9)–(1.10) alone.
