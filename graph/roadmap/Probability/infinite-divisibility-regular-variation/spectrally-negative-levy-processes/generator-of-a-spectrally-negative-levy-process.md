# Generator of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Lévy–Khintchin triple $(\gamma, \sigma, \nu)$ as on that page, so $\nu$ is carried by $(-\infty, 0)$ and

$$\psi(\lambda) = \gamma\lambda + \tfrac{\sigma^2}{2}\lambda^2 + \int_{(-\infty,0)} (e^{\lambda y} - 1 - \lambda y \mathbf 1_{\{|y| \le 1\}})\,\nu(dy).$$

For a [sufficiently smooth](../../../Economics/actuarial-mathematics/ruin-and-dividend-theory/dividend-control/barrier-strategies-in-de-finetti-s-problem/sufficiently-smooth-functions.md) function $f$ and a point $x > 0$ at which the integral below converges absolutely, put

$$\Gamma f(x) = \gamma f'(x) + \frac{\sigma^2}{2} f''(x) + \int_{(-\infty, 0)} \bigl(f(x + y) - f(x) - f'(x)\, y\, \mathbf 1_{\{|y| \le 1\}}\bigr)\, \nu(dy),$$

where the term $\tfrac{\sigma^2}{2} f''(x)$ is read as $0$ when $\sigma = 0$ (then $f''$ need not exist when $X$ has paths of bounded variation).

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): the triple $(\gamma, \sigma, \nu)$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](../../../Economics/actuarial-mathematics/ruin-and-dividend-theory/dividend-control/barrier-strategies-in-de-finetti-s-problem/sufficiently-smooth-functions.md): the domain.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 5 (the operator before Lemma 4). The source writes $\nu$ for the Lévy measure of the jumps of $-X$, carried by $(0, \infty)$, and the compensator indicator $\mathbf 1_{\{0 < y < 1\}}$; this page uses the triple of the linked definition, whose indicator is $\mathbf 1_{\{|y| \le 1\}}$, so the drift $\gamma$ is that of the linked page.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 5.1 (the extended generator on $C^2$ functions of compact support, with $\nu$ on $(-\infty, 0)$).
