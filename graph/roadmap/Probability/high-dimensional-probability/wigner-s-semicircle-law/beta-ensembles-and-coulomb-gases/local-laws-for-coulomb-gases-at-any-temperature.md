# Local laws for Coulomb gases at any temperature

For a $d$-dimensional Coulomb gas ($d \ge 2$) at any inverse temperature $\beta > 0$, in cubes of blown-up side length $R$ at least a minimal length scale $\rho_\beta$ inside the region where the blown-up thermal equilibrium density is bounded above and below, the local next-order energy, the discrepancy between the number of points and the background mass, linear statistics and the nearest-neighbour distances all have exponential moments controlled by $C\beta\chi(\beta)R^d$ or $C\beta\chi(\beta)\rho_\beta^d$.

**Model.** Let $d \ge 2$, $\beta > 0$ and $N \ge 1$, let $g(x) = -\log|x|$ if $d = 2$ and $g(x) = |x|^{2-d}$ if $d \ge 3$, and put $\theta := \beta N^{2/d}$. Let $V : \mathbb{R}^d \to \mathbb{R}$ satisfy

$$
\int_{\mathbb{R}^d} \exp\bigl(-\min(1, \theta)\, V\bigr) < \infty, \qquad V + g \to +\infty \ \text{ as } |x| \to \infty.
$$

The source's Coulomb gas is the probability measure on $(\mathbb{R}^d)^N$

$$
d\mathbb{P}_{N,\beta}(X_N) = \frac{1}{Z_{N,\beta}} \exp\bigl(-\beta N^{\frac2d - 1} H_N(X_N)\bigr)\, dX_N, \qquad H_N(X_N) = \frac12 \sum_{1 \le i \ne j \le N} g(x_i - x_j) + N \sum_{i=1}^N V(x_i),
$$

the [canonical Gibbs measure of a Coulomb gas](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md) in the source's normalization of $\beta$ and $V$. The **thermal equilibrium measure** $\mu_\theta$ is the probability density on $\mathbb{R}^d$ minimizing

$$
\mathcal{E}_\theta(\mu) = \frac12 \iint g(x - y)\, d\mu(x)\, d\mu(y) + \int V\, d\mu + \frac{1}{\theta} \int \mu \log \mu.
$$

The blown-up configuration is $x_i' = N^{1/d} x_i$, and $\mu := \mu_\theta'$ is the blown-up thermal equilibrium measure, of density $\mu_\theta'(x) = \mu_\theta(N^{-1/d}x)$ and mass $N$. Put $\chi(\beta) = 1$ if $d \ge 3$ and $\chi(\beta) = 1 + \max(-\log\beta, 0)$ if $d = 2$.

**Theorem (Armstrong–Serfaty, Theorem 1).** Assume that $0 < m \le \mu \le \Lambda$ in a set $\Sigma \subseteq \mathbb{R}^d$ and, if $d = 2$, also that $\mu(\Sigma^c) \le CN/\log N$, that $\iint g(x - y)\, d\mu(x)\, d\mu(y) \ge -CN^2\log N$, and the logarithmic moment condition (1.13) of the source. There is a constant $C > 0$, depending only on $d$, $m$, $\Lambda$ and, if $d = 2$, the constants in the first two of these conditions, such that the following holds with

$$
\rho_\beta = C \max\Bigl(1,\ \beta^{-\frac12}\chi(\beta)^{\frac12},\ \beta^{\frac{1}{d-2} - 1}\mathbf{1}_{d \ge 5}\Bigr).
$$

Let $\square_R(x)$ be a cube of side $R \ge \rho_\beta$ centered at $x$ with

$$
\operatorname{dist}(\square_R(x), \partial\Sigma) \ge C \max\left( \left(\frac{N^{1/d}}{\max\bigl(1, \beta^{-\frac12}\chi(\beta)^{\frac12}\bigr)}\right)^{-\frac23} N^{\frac1d},\ N^{\frac{1}{d+2}} \right),
$$

and let $D := \int_{\square_R(x)} \bigl(\sum_{i=1}^N \delta_{x_i'} - d\mu\bigr)$ be the discrepancy in the cube. Then:

1. (energy) $\bigl|\log \mathbb{E}_{\mathbb{P}_{N,\beta}} \exp\bigl(\frac12 \beta \mathsf{F}^{\square_R(x)}\bigr)\bigr| \le C\beta\chi(\beta)R^d$, where $\mathsf{F}^{\square_R(x)}$ is the next-order electric energy of the blown-up configuration localized in $\square_R(x)$, defined in (2.21)–(2.24) of the source with $U = \mathbb{R}^d$ and $\Omega = \square_R(x)$;
2. (fluctuations) $\bigl|\log \mathbb{E}_{\mathbb{P}_{N,\beta}} \exp\bigl(\frac{\beta}{C} R^{2(1-d)} \rho_\beta^{d-1} D^2\bigr)\bigr| \le C\beta\chi(\beta)\rho_\beta^d$ and $\bigl|\log \mathbb{E}_{\mathbb{P}_{N,\beta}} \exp\bigl(\frac{\beta}{C} \frac{D^2}{R^{d-2}} \min(1, \frac{|D|}{R^d})\bigr)\bigr| \le C\beta\chi(\beta)R^d$;
3. (linear statistics) for every 1-Lipschitz function $\varphi$ supported in $\square_R(x)$, $\bigl|\log \mathbb{E}_{\mathbb{P}_{N,\beta}} \exp\bigl(\frac{\beta}{CR^d} \bigl(\int_{\mathbb{R}^d} \varphi\, (\sum_{i=1}^N \delta_{x_i'} - \mu)\bigr)^2\bigr)\bigr| \le C\beta\chi(\beta)R^d \|\nabla\varphi\|_{L^\infty}^2$;
4. (minimal distance) for every point $x_i'$ of the blown-up configuration satisfying the distance condition above, with $r_i = \min\bigl(\min_{j \ne i}|x_i' - x_j'|, \frac14\bigr)$, $\bigl|\log \mathbb{E}_{\mathbb{P}_{N,\beta}} \exp\bigl(\frac{\beta}{2} g(r_i)\bigr)\bigr| \le C\beta\chi(\beta)\rho_\beta^d$.

## Remarks

The source's claims beyond the statement above. Armstrong and Serfaty (2021), p. 7: "(1.18) provides a bound on the variance of the number of points in $\square_R$ by $C\rho_\beta R^{2(d-1)}$." On the minimal length scale, p. 8: "We believe that the lengthscale $\max(1, \beta^{-\frac12}\chi(\beta)^{\frac12})$ is optimal in all dimension (or optimal up to the logarithmic correction in dimension $d = 2$)."

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for:

1. **The thermal equilibrium measure** (equations (1.6)–(1.7) and (2.1)): its existence under the two conditions on $V$, which the source takes from Armstrong and Serfaty, *Thermal approximation of the equilibrium measure and obstacle problem*, and its Euler–Lagrange equation (2.1).
2. **Splitting and electric formulation** (§2.1, Lemma 2.1; §2.2, Lemma 2.2): the splitting formula (2.3), which expands $H_N$ around $N\mu_\theta$ and separates the leading-order term from the next-order energy, and the electric representation of the next-order energy with truncation at nearest-neighbour distances.
3. **Local Neumann and Dirichlet energies** (§2.3, equations (2.21)–(2.27); §2.4): the energy $\mathsf{F}^\Omega(X_N, U)$ localized in a closed set $\Omega$, its Dirichlet counterpart, and their partition functions.
4. **Sub- and superadditivity, and screening** (§3.2, Lemma 3.5; §3.3, Proposition 3.8; §4, Proposition 4.1 and Corollary 4.3): the Neumann energy is subadditive and the Dirichlet energy superadditive, and screening compares the two on mesoscopic cubes with a quantitative boundary error.
5. **The multiscale bootstrap** (§5, Proposition 5.1 and Corollary 5.2): the exponential energy bound passes from the macroscopic scale down to cubes of side $\rho_\beta$. With the estimates (B.7) and (B.15) of Appendix B, this gives the four conclusions (§5.1, p. 44).

## Sources

- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, Ann. Probab. 49 (2021), no. 1, 46–121, [DOI](https://doi.org/10.1214/20-AOP1445); read in [arXiv:1906.09848v3](https://arxiv.org/abs/1906.09848v3): §1.1, equations (1.1)–(1.7), pp. 1–3; §1.2, assumptions (1.9)–(1.13), equation (1.14) and Theorem 1 with (1.15)–(1.21), pp. 4–6, and the comments after it, pp. 6–8; §2, pp. 15–21; §§3–4, pp. 21–40, for the steps named in the expansion; §5, Proposition 5.1, Corollary 5.2 and the proof of Theorem 1, pp. 40–44.
