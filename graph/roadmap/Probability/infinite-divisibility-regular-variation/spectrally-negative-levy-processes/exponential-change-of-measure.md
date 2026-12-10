# Exponential change of measure for a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and laws $P_x$ on its filtration $(\mathcal F_t)$, and let $c \ge 0$. There are probability measures $P^c_x$ with

$$\frac{dP^c_x}{dP_x}\Big|_{\mathcal F_t} = e^{c(X_t - x) - \psi(c) t} \qquad (t \ge 0),$$

and under $P^c_x$ the process $X$ is again a spectrally negative Lévy process started at $x$, with Laplace exponent $\psi_c(\theta) = \psi(\theta + c) - \psi(c)$ for $\theta \ge 0$ and Lévy measure $e^{cy}\nu(dy)$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\nu$.

## Proof depends on

- [Exponential martingale of a spectrally negative Lévy process](exponential-martingale-of-a-spectrally-negative-levy-process.md): the densities $M_t$ have mean $1$ and form a martingale, so the measures $M_t\,dP_x$ on $\mathcal F_t$ are consistent and determine $P^c_x$.
- [Exponential moments of a spectrally negative Lévy process](exponential-moments-of-a-spectrally-negative-levy-process.md): for $s \le t$ and $\theta \ge 0$, $E^c_x[e^{\theta(X_t - X_s)} \mid \mathcal F_s]$ $= E[e^{(\theta + c)X_{t-s}}]e^{-\psi(c)(t-s)}$ $= e^{(t-s)(\psi(\theta + c) - \psi(c))}$, so under $P^c_x$ the increments are independent and stationary with Laplace exponent $\psi_c$; the product form of the density shows the jumps keep their sign, with Lévy measure $e^{cy}\nu(dy)$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "Exponential change of measure", equations (2.2) and (2.3) and the Lévy measure $e^{cx}\Pi(dx)$.
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (the change of measure before relation (1); the source writes the tilted Lévy measure as $e^{-\Phi(q)x}\nu(dx)$ on $(0, \infty)$ in its convention).
