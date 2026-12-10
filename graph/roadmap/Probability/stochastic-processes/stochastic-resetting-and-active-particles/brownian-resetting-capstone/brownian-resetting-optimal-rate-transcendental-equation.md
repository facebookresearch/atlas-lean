# Transcendental optimality equation and unique optimal resetting rate

Minimizing $\mathrm{MFPT}(r) = (e^{\sqrt{r/D}\,x_0} - 1)/r$ in the dimensionless variable $z = \sqrt{r/D}\,x_0 > 0$ yields the exact transcendental equation $z/2 = 1 - e^{-z}$ with a unique positive solution $z^* \approx 1.593624$ giving the unique optimal resetting rate $r^* = (z^*)^2 D / x_0^2$.

Fix diffusivity $D > 0$ and initial distance $x_0 > 0$, and introduce the dimensionless resetting parameter $z = \sqrt{r / D}\,x_0 > 0$ (so $r = D z^2 / x_0^2$). Then

$$
\mathrm{MFPT}(r) = \frac{x_0^2}{D}\,g(z), \qquad g(z) = \frac{e^z - 1}{z^2} \quad (z > 0).
$$

Differentiating gives

$$
g'(z) = \frac{2 e^z}{z^3}\,h(z), \qquad h(z) = \frac{z}{2} - 1 + e^{-z} \quad (z > 0).
$$

Because $h(0) = 0$, $h'(z) = \frac{1}{2} - e^{-z}$ changes sign strictly once at $z = \ln 2$, $h''(z) = e^{-z} > 0$ (strict convexity), $h(\ln 2) = \frac{\ln 2 - 1}{2} < 0$, and $\lim_{z \to \infty} h(z) = +\infty$, the transcendental equation

$$
\frac{z}{2} = 1 - e^{-z}
$$

has a unique strictly positive root $z^* \in (\ln 2, 2)$, given explicitly via the principal Lambert $W$ branch by $z^* = 2 + W_0(-2 e^{-2}) \approx 1.5936242600$. Moreover $g'(z) < 0$ on $(0, z^*)$ and $g'(z) > 0$ on $(z^*, \infty)$ with $g''(z^*) = \frac{2 e^{z^*}(\frac{1}{2} - e^{-z^*})}{(z^*)^3} > 0$. Therefore $r \mapsto \mathrm{MFPT}(r)$ attains its unique finite global minimum on $(0, \infty)$ at

$$
r^* = \frac{(z^*)^2 D}{x_0^2} \approx 2.539638\,\frac{D}{x_0^2}, \qquad \mathrm{MFPT}(r^*) = \frac{x_0^2}{D}\,\frac{1}{z^*(2 - z^*)} \approx 1.544139\,\frac{x_0^2}{D}.
$$

## Depends on

- [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md)
- [Principal real branch of the Lambert W function](../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/lambert-w.md)

## Proof depends on

- [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md)

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
