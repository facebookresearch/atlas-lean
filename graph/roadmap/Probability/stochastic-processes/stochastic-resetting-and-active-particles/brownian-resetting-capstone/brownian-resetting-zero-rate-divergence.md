# Zero-rate limit and recovery of infinite Brownian mean hitting time

Removing Poisson resetting by taking $r \to 0^+$ yields the divergence $\mathrm{MFPT}(r) \sim x_0 / \sqrt{r D} \to +\infty$, consistent with the infinite mean first-passage time of unreset one-dimensional Brownian motion.

Fix diffusivity $D > 0$ and initial distance $x_0 > 0$. Expanding the exponential in $\mathrm{MFPT}(r) = (e^{\sqrt{r / D}\,x_0} - 1) / r$ around $r = 0^+$ yields, for every $r > 0$,

$$
\mathrm{MFPT}(r) = \frac{x_0}{\sqrt{r D}} + \frac{x_0^2}{2 D} + \sum_{k=3}^{\infty} \frac{x_0^k}{k!\,D^{k/2}}\,r^{(k - 2)/2}.
$$

**Zero-rate hypothesis-removal limit.** As $r \to 0^+$,

$$
\mathrm{MFPT}(r) = \frac{x_0}{\sqrt{r D}} + \frac{x_0^2}{2 D} + O\bigl(\sqrt{r}\bigr) \longrightarrow +\infty,
$$

consistent with the infinite mean hitting time $\mathbb{E}_{x_0}[T_0] = +\infty$ of unreset 1D Brownian motion and demonstrating that $r > 0$ is necessary for a finite mean search time.

**Large-rate divergence.** As $r \to +\infty$, $\mathrm{MFPT}(r) \sim r^{-1} e^{\sqrt{r / D}\,x_0} \to +\infty$, because overly frequent resets prevent the diffusing searcher from traversing the distance $x_0$ to the target.

## Depends on

- [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md)
- [Survival probability and Laplace transform of one-dimensional Brownian motion](brownian-half-line-survival-laplace-transform.md)

## Proof depends on

- [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
