# Anderson's lemma for Gaussian convolutions

For any centered nondegenerate Gaussian measure $N_d(0, \Sigma)$ on $\mathbb{R}^d$, any Borel probability measure $M$ on $\mathbb{R}^d$, and any bowl-shaped (symmetric quasi-convex) loss $\ell : \mathbb{R}^d \to [0, \infty)$, convolving with $M$ cannot reduce expected loss: $\int \ell\,d(N_d(0, \Sigma) * M) \ge \int \ell\,dN_d(0, \Sigma)$.

Let $d \ge 1$, let $\Sigma \in \mathbb{R}^{d \times d}$ be symmetric positive definite ($\Sigma \succ 0$), and let $\ell : \mathbb{R}^d \to [0, \infty)$ be a *bowl-shaped* loss function:

- $\ell(-x) = \ell(x)$ for every $x \in \mathbb{R}^d$; and
- for every $c \ge 0$, the sublevel set $C_c = \{x \in \mathbb{R}^d : \ell(x) \le c\}$ is convex and closed (hence Borel measurable, and $\ell$ is lower semicontinuous).

Then:

1. *Anderson's shift inequality:* for every closed convex centrally symmetric set $C \subseteq \mathbb{R}^d$ ($-C = C$) and every shift $y \in \mathbb{R}^d$,

$$
N_d(0, \Sigma)(C + y) \le N_d(0, \Sigma)(C).
$$

2. *Convolution risk dominance:* for every Borel probability measure $M$ on $\mathbb{R}^d$,

$$
\int_{\mathbb{R}^d} \ell(x)\,\bigl(N_d(0, \Sigma) * M\bigr)(dx) \ge \int_{\mathbb{R}^d} \ell(x)\,N_d(0, \Sigma)(dx)
$$

in $[0, \infty]$.

## Proof sketch

For (1), fix a closed convex symmetric set $C \subseteq \mathbb{R}^d$ and any $y \in \mathbb{R}^d$. Because $C = -C$ is convex, the midpoint set $\frac{1}{2}((C + y) + (C - y))$ is contained in $C$. The Lebesgue density $\varphi_\Sigma(x) = (2\pi)^{-d/2}(\det \Sigma)^{-1/2}\exp(-\frac{1}{2}x^\top \Sigma^{-1} x)$ is even and log-concave: for all $u, v \in \mathbb{R}^d$, $\varphi_\Sigma(\frac{u+v}{2}) \ge \sqrt{\varphi_\Sigma(u)\varphi_\Sigma(v)}$. Applying the Prékopa–Leindler inequality (or Brunn–Minkowski to superlevel sets of $\varphi_\Sigma$ intersected with $C \pm y$) yields

$$
N_d(0, \Sigma)(C) \ge \sqrt{N_d(0, \Sigma)(C + y)\,N_d(0, \Sigma)(C - y)} = N_d(0, \Sigma)(C + y),
$$

where the equality uses symmetry of $C$ and $\varphi_\Sigma$.

For (2), applying Fubini–Tonelli to the layer-cake identity $\ell(x) = \int_0^\infty \mathbf{1}_{\{\ell(x) > c\}}\,dc = \int_0^\infty (1 - \mathbf{1}_{C_c}(x))\,dc$ gives

$$
\int_{\mathbb{R}^d} \ell(x)\,\bigl(N_d(0, \Sigma) * M\bigr)(dx) = \int_{\mathbb{R}^d} \int_0^\infty \bigl(1 - N_d(0, \Sigma)(C_c - y)\bigr)\,dc\,M(dy) \ge \int_0^\infty \bigl(1 - N_d(0, \Sigma)(C_c)\bigr)\,dc = \int_{\mathbb{R}^d} \ell(x)\,N_d(0, \Sigma)(dx),
$$

using (1) on every centrally symmetric closed convex sublevel set $C_c$.

## Depends on

- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Prékopa–Leindler inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)
- [Brunn–Minkowski inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/brunn-minkowski.md)

## Sources

- T. W. Anderson, "The integral of a symmetric unimodal function over a symmetric convex set and some probability inequalities", *Proceedings of the American Mathematical Society* 6(2) (1955), 170–176, Theorem 1, [DOI:10.1090/S0002-9939-1955-0069229-1](https://doi.org/10.1090/S0002-9939-1955-0069229-1).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 8.5, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Lemma 38.4, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
