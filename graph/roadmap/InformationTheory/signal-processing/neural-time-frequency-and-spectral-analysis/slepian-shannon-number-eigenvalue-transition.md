# Slepian $2NW$ Shannon-number eigenvalue phase transition

The DPSS concentration eigenvalues exhibit a sharp step-function transition around the Shannon number $2 N W$: roughly $2 N W$ tapers achieve concentration exponentially close to $1$, with an $O(\log N)$ transition zone to values near $0$.

**Theorem (Slepian 1978; Karnik–Romberg–Davenport 2021).** Fix a half-bandwidth $W \in (0, 1/2)$ and let $\lambda_0(N, W) > \dots > \lambda_{N-1}(N, W)$ be the DPSS eigenvalues of $T(N, W)$. Then:

1. **Exact trace identity:** $\sum_{k=0}^{N-1} \lambda_k(N, W) = \operatorname{tr}(T(N, W)) = 2 N W$.

2. **Sharp plunge around $2NW$:** For every fixed $\varepsilon \in (0, 1/2)$, the count of eigenvalues inside the transition interval $(\varepsilon, 1 - \varepsilon)$ satisfies the asymptotic law

$$
\#\bigl\{k : \varepsilon < \lambda_k(N, W) < 1 - \varepsilon\bigr\} = \frac{2}{\pi^2}\,\log\!\left(\frac{1 - \varepsilon}{\varepsilon}\right)\,\log N + o(\log N) \qquad (N \to \infty),
$$

while the number of eigenvalues satisfying $\lambda_k(N, W) \ge 1 - \varepsilon$ is $2 N W - O(\log N)$, and for any fixed $b \in \mathbb{R}$, $\lambda_{\lfloor 2NW + (b/\pi)\log N \rfloor}(N, W) \to (1 + e^{\pi b})^{-1}$ (the discrete analogue of Landau–Widom's 1980 continuous-operator transition law).

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)

## Proof depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](slepian-spectral-concentration-optimality.md)
- [Finite-sample bound for the DPSS transition count](dpss-finite-sample-transition-count.md)
- [Exponential bounds on the DPSS eigenvalue tails](dpss-eigenvalue-tail-bounds.md)

## Expansion

The exterior sinc Gram limit, the displacement estimate for the singular values, which is uniform in the truncation length, and the singular-value counting lemma give a finite-sample upper bound on the width of the transition. The exponential tail bounds quantify how close the eigenvalues are to $1$ and $0$ on either side of $2NW$. A separate fixed-bandwidth asymptotic argument is needed for the logistic limit and the exact leading coefficient of the transition count.

## Sources

- D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The discrete case", *Bell System Technical Journal* 57(5) (1978), 1371–1430, Sections 2.5 and 3, [doi:10.1002/j.1538-7305.1978.tb02104.x](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x).
- S. Karnik, J. Romberg and M. A. Davenport, "Improved bounds for the eigenvalues of prolate spheroidal wave functions and discrete prolate spheroidal sequences", *Applied and Computational Harmonic Analysis* 55 (2021), 97–128, Theorem 1, [doi:10.1016/j.acha.2021.04.005](https://doi.org/10.1016/j.acha.2021.04.005).
- H. J. Landau and H. Widom, "Eigenvalue distribution of time and frequency limiting", *Journal of Mathematical Analysis and Applications* 77(2) (1980), 469–481, Theorem 1 (continuous-time analogue), [doi:10.1016/0022-247X(80)90241-3](https://doi.org/10.1016/0022-247X(80)90241-3).
