# Sommerfeld expansion and linear low-temperature specific heat

For smooth observables $H(\varepsilon)$ integrated against the Fermi–Dirac occupation function as $\beta \mu \to +\infty$, the Sommerfeld expansion yields an asymptotic series in $(k_B T)^2$, proving that the low-temperature specific heat of the ideal three-dimensional Fermi gas is linear in $T$.

Let $H : [0, \infty) \to \mathbb{R}$ be $C^{2M+2}$ on a neighborhood of $\mu > 0$ (with $M \ge 1$), measurable on $[0, \infty)$, and of at most polynomial growth ($|H(\varepsilon)| \le C(1 + \varepsilon)^r$ for some $C, r > 0$). Let $f_{\beta,\mu}(\varepsilon) = (e^{\beta(\varepsilon - \mu)} + 1)^{-1}$ for $\beta > 0$.

**Theorem (Sommerfeld, 1928).**

1. (Asymptotic expansion.) As $\beta \to +\infty$ at fixed $\mu > 0$,

$$
\int_0^{\infty} H(\varepsilon)\, f_{\beta,\mu}(\varepsilon)\, d\varepsilon = \int_0^{\mu} H(\varepsilon)\, d\varepsilon + \sum_{n=1}^{M} 2\big(1 - 2^{1 - 2n}\big)\, \zeta(2n)\, \beta^{-2n}\, H^{(2n-1)}(\mu) + O\big(\beta^{-2M-2}\big),
$$

with leading thermal coefficient $2(1 - 2^{-1})\zeta(2) = \pi^2 / 6$ and next coefficient $7\pi^4 / 360$. In particular, for $M = 1$,

$$
\int_0^{\infty} H(\varepsilon)\, f_{\beta,\mu}(\varepsilon)\, d\varepsilon = \int_0^{\mu} H(\varepsilon)\, d\varepsilon + \frac{\pi^2}{6\beta^2}\, H'(\mu) + O(\beta^{-4}).
$$

2. (Degenerate 3D ideal Fermi gas specific heat.) Applying the expansion to the density of states $D(\varepsilon) = C_3 \varepsilon^{1/2}$ ($C_3 = \frac{3\rho}{2\varepsilon_F^{3/2}}$) at fixed particle density $\rho > 0$ gives the chemical potential shift

$$
\mu(\beta, \rho) = \varepsilon_F \Big(1 - \frac{\pi^2}{12}(\beta \varepsilon_F)^{-2} + O\big((\beta \varepsilon_F)^{-4}\big)\Big),
$$

and (with $k_B = 1$, $T = \beta^{-1}$)

$$
u^{\mathrm{F}}(T, \rho) = \frac{3}{5}\rho\varepsilon_F + \frac{\pi^2}{4}\,\rho\,\frac{T^2}{\varepsilon_F} + O(T^4),
\qquad
c_V(T) = \frac{\partial u^{\mathrm{F}}}{\partial T} = \frac{\pi^2}{2}\,\rho\,\frac{T}{\varepsilon_F} + O(T^3).
$$

## Depends on

- [Zero-temperature Fermi sea and degeneracy pressure of the ideal Fermi gas](ideal-fermi-gas-zero-temperature-fermi-sea.md): Fermi energy $\varepsilon_F$, zero-temperature density, and ground-state energy density
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): Fermi–Dirac occupation function $f_{\beta,\mu}(\varepsilon)$

## Proof depends on

- [Zero-temperature Fermi sea and degeneracy pressure of the ideal Fermi gas](ideal-fermi-gas-zero-temperature-fermi-sea.md): density-of-states integral for the 3D ideal Fermi gas
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): integration by parts with $-f'_{\beta,\mu}$ and even-moment evaluation $\int_{-\infty}^{\infty} x^{2n} e^x (e^x + 1)^{-2} dx$

## Sources

- A. Sommerfeld, "Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik", *Zeitschrift für Physik* 47 (1928), 1–32, [doi:10.1007/BF01391052](https://doi.org/10.1007/BF01391052).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics*, Saunders College, 1976, Appendix C, Eqs. (C.1)–(C.14), [ISBN 978-0-03-083993-1](https://www.cengage.com/c/solid-state-physics-1e-ashcroft-mermin/9780030839931/).
- R. K. Pathria and P. D. Beale, *Statistical Mechanics*, 3rd ed., Academic Press, 2011, Chapter 8, §8.1 and Appendix E, [doi:10.1016/C2009-0-62310-2](https://doi.org/10.1016/C2009-0-62310-2).
