# Wigner surmise for the 2x2 GUE and quadratic level repulsion

For the $2 \times 2$ GUE matrix $H$, the normalized eigenvalue spacing $s = (\lambda_1 - \lambda_2)/\mathbb{E}[\lambda_1 - \lambda_2]$ has the exact Wigner surmise density $p_{\mathrm{GUE}}(s) = \frac{32}{\pi^2} s^2 e^{-4s^2/\pi}$ on $[0, \infty)$, with unit integral, unit mean spacing, and quadratic level repulsion $p_{\mathrm{GUE}}(s) \sim \frac{32}{\pi^2} s^2$ as $s \to 0^+$.

Let $H = \begin{pmatrix} x & u + iv \\ u - iv & y \end{pmatrix}$ be the $2 \times 2$ GUE matrix with independent $x, y \sim \mathcal{N}(0, 1)$ and $u, v \sim \mathcal{N}(0, 1/2)$, and let $\Delta = \lambda_1 - \lambda_2 > 0$ be its eigenvalue gap.

1. **Mean spacing:** Integrating $f_\Delta(\Delta) = \frac{1}{2\sqrt{\pi}} \Delta^2 e^{-\Delta^2/4}$ via $w = \Delta^2 / 4$ gives

    $$
    \mu_{\mathrm{GUE}} := \mathbb{E}[\Delta] = \frac{1}{2\sqrt{\pi}} \int_0^\infty \Delta^3 e^{-\Delta^2 / 4}\, d\Delta = \frac{4}{\sqrt{\pi}} \int_0^\infty w e^{-w}\, dw = \frac{4}{\sqrt{\pi}}.
    $$

2. **Normalized gap density (Wigner surmise for $\beta = 2$):** The unit-mean normalized spacing $s := \Delta / \mu_{\mathrm{GUE}} = \frac{\sqrt{\pi}}{4}\Delta$ has exact probability density on $[0, \infty)$ given by

    $$
    p_{\mathrm{GUE}}(s) = \frac{32}{\pi^2}\, s^2 \exp\!\left(-\frac{4 s^2}{\pi}\right), \qquad s \ge 0,
    $$

    satisfying exact normalization, unit mean spacing, and exact second moment:

    $$
    \int_0^\infty p_{\mathrm{GUE}}(s)\, ds = 1, \qquad \int_0^\infty s\, p_{\mathrm{GUE}}(s)\, ds = 1, \qquad \int_0^\infty s^2\, p_{\mathrm{GUE}}(s)\, ds = \frac{3\pi}{8}.
    $$

3. **Quadratic eigenvalue repulsion:** As $s \to 0^+$, $p_{\mathrm{GUE}}(s) = \frac{32}{\pi^2} s^2 + O(s^4)$ vanishes quadratically ($p_{\mathrm{GUE}}(0) = p'_{\mathrm{GUE}}(0) = 0$), and small-gap probabilities decay cubically as $\mathbb{P}(s \le \varepsilon) = \frac{32}{3\pi^2}\varepsilon^3 + O(\varepsilon^5)$ for $\varepsilon \downarrow 0$, reflecting the codimension-$3$ constraint $x - y = u = v = 0$ required for an eigenvalue collision in the space of $2 \times 2$ complex Hermitian matrices.

## Depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [Exact joint eigenvalue density of the 2x2 GUE](two-by-two-gue-exact-joint-eigenvalue-density.md)

## Proof depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [Exact joint eigenvalue density of the 2x2 GUE](two-by-two-gue-exact-joint-eigenvalue-density.md)

## Sources

- M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press (2004), [Academic Press](https://shop.elsevier.com/books/random-matrices/mehta/978-0-12-088409-4), Chapter 1, Section 1.5, equation (1.5.5).
- P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), [Princeton University Press](https://doi.org/10.1515/9781400835416), Chapter 1, Section 1.3, equation (1.13).
