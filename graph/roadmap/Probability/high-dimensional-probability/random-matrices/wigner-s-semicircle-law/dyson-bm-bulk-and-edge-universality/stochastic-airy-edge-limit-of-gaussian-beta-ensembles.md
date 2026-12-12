# Stochastic Airy edge limit of the Gaussian beta-ensembles

For every $\beta > 0$, the rescaled largest eigenvalues $n^{1/6}(2\sqrt{n} - \lambda_\ell)$ of the Gaussian $\beta$-ensemble converge in distribution to the lowest eigenvalues of the stochastic Airy operator $-\frac{d^2}{dx^2} + x + \frac{2}{\sqrt{\beta}}\, b'_x$ on the half-line.

Let $\beta > 0$ and let $b$ be a standard Brownian motion with $b_0 = 0$ (so $b'$ is white noise). Let $L_*$ be the space of functions $f : [0, \infty) \to \mathbb{R}$ with $f(0) = 0$ and $\|f\|_*^2 := \int_0^\infty \bigl((f')^2 + (1 + x) f^2\bigr)\, dx < \infty$. A pair $(\psi, \lambda) \in L_* \times \mathbb{R}$ is an *eigenfunction and eigenvalue of the stochastic Airy operator* $\mathcal{H}_\beta = -\frac{d^2}{dx^2} + x + \frac{2}{\sqrt{\beta}}\, b'_x$ when $\|\psi\|_{L^2} = 1$ and, for all $x \ge 0$,

$$
\psi'(x) - \psi'(0) = \frac{2}{\sqrt{\beta}}\, \psi(x)\, b_x + \int_0^x \Bigl[(y - \lambda)\, \psi(y) - \frac{2}{\sqrt{\beta}}\, b_y\, \psi'(y)\Bigr]\, dy,
$$

which is $\mathcal{H}_\beta \psi = \lambda \psi$ in the sense of distributions. For $n \ge 1$ let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ be the Gaussian $\beta$-ensemble with joint density

$$
\frac{1}{Z_n^\beta}\, e^{-\frac{\beta}{4} \sum_{k=1}^n \lambda_k^2} \prod_{j < k} |\lambda_j - \lambda_k|^{\beta}.
$$

Then, with probability one, the set of eigenvalues of $\mathcal{H}_\beta$ has, for each $k \ge 0$, a well-defined $(k+1)$-st lowest element $\Lambda_k$. Moreover, for every $k \ge 1$ the vector

$$
\Bigl(n^{1/6}\bigl(2\sqrt{n} - \lambda_\ell\bigr)\Bigr)_{\ell = 1, \dots, k}
$$

converges in distribution as $n \to \infty$ to $(\Lambda_0, \Lambda_1, \dots, \Lambda_{k-1})$.

## Proof depends on

- [Dumitriu–Edelman tridiagonal matrix model for Gaussian beta-ensembles](../beta-ensembles-and-coulomb-gases/dumitriu-edelman-hermite-beta-tridiagonal-model.md)

## Sources

- J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion*, J. Amer. Math. Soc. 24 (2011), no. 4, 919–944, [DOI](https://doi.org/10.1090/S0894-0347-2011-00703-0), Section 1, equations (1.1), (1.5)–(1.7), Theorem 1.1, and Section 2, Definition 2.1 (numbering as in arXiv:math/0607331v4).
