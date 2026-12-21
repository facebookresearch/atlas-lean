# Vanishing level repulsion for decoupled 2x2 diagonal Gaussians

Setting the off-diagonal coupling $u = v = 0$ in the $2 \times 2$ GUE produces $H_0 = \operatorname{diag}(x, y)$ with independent $x, y \sim \mathcal{N}(0, 1)$, whose normalized eigenvalue spacing has half-normal density $p_{2,\mathrm{diag}}(s) = \frac{2}{\pi} e^{-s^2/\pi}$ satisfying $p_{2,\mathrm{diag}}(0) = \frac{2}{\pi} > 0$, eliminating level repulsion.

Let $H_0 = \operatorname{diag}(x, y)$ be the decoupled $2 \times 2$ diagonal Gaussian matrix obtained by setting $u = v = 0$ with independent $x, y \sim \mathcal{N}(0, 1)$. Then $x - y \sim \mathcal{N}(0, 2)$, so the eigenvalue gap $\Delta_0 := |x - y|$ has half-normal density $f_{\Delta_0}(r) = \frac{1}{\sqrt{\pi}} e^{-r^2 / 4}$ on $[0, \infty)$ and exact mean spacing

$$
\mu_{\mathrm{diag}} := \mathbb{E}[|x - y|] = \frac{1}{\sqrt{\pi}} \int_0^\infty r e^{-r^2/4}\, dr = \frac{2}{\sqrt{\pi}}.
$$

Consequently, the unit-mean normalized gap $s := \Delta_0 / \mu_{\mathrm{diag}} = \frac{\sqrt{\pi}}{2} |x - y|$ has exact probability density on $[0, \infty)$ given by

$$
p_{2,\mathrm{diag}}(s) = \frac{2}{\pi} \exp\!\left(-\frac{s^2}{\pi}\right), \qquad s \ge 0,
$$

which satisfies $\int_0^\infty p_{2,\mathrm{diag}}(s)\, ds = 1$, $\int_0^\infty s\, p_{2,\mathrm{diag}}(s)\, ds = 1$, and strictly positive density at zero, $p_{2,\mathrm{diag}}(0) = \frac{2}{\pi} > 0$. Thus small-gap probabilities decay only linearly as $\mathbb{P}(s \le \varepsilon) = \frac{2}{\pi}\varepsilon + O(\varepsilon^3)$ as $\varepsilon \downarrow 0$, confirming that removing the off-diagonal coupling removes the codimension-$3$ collision barrier and destroys level repulsion.

## Depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [The 2x2 Gaussian unitary ensemble and its decoupled diagonal model](two-by-two-gue-and-decoupled-ensemble.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Sources

- M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press (2004), [Academic Press](https://shop.elsevier.com/books/random-matrices/mehta/978-0-12-088409-4), Chapter 1, Section 1.5.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.6.
