# CUE log-characteristic polynomial converges to a 1D log-correlated Gaussian field

For a Haar-distributed $N \times N$ unitary matrix $U_N$, the log-characteristic polynomial $\log\det(I - e^{-i\theta} U_N)$ converges in distribution in $H^{-s}(S^1)$ ($s > 0$) to a complex log-correlated Gaussian field whose real and imaginary parts are related by minus the periodic Hilbert transform ($h_2 = -H h_1$), each with covariance $-\frac{1}{2}\log|e^{i\theta} - e^{i\phi}|$.

Let $U_N$ be drawn from Haar measure on the unitary group $U(N)$ ($N \ge 1$), and write the Fourier series of the log-characteristic polynomial on the unit circle $S^1$ as

$$
\log\det(I - e^{-i\theta} U_N) = -\sum_{k=1}^\infty \frac{\operatorname{tr}(U_N^k)}{k}\, e^{-ik\theta}, \qquad \theta \in [0, 2\pi).
$$

Let $(Z_k)_{k \ge 1}$ be i.i.d. standard complex Gaussian random variables ($\mathbb{E}[Z_k] = \mathbb{E}[Z_k^2] = 0$, $\mathbb{E}[|Z_k|^2] = 1$), and define the limiting analytic random generalized function $X(\theta) := -\sum_{k=1}^\infty \frac{Z_k}{\sqrt{k}} e^{-ik\theta}$ in the Sobolev space $H^{-s}(S^1)$ for every $s > 0$. Then:

1. **Convergence to a 1D log-correlated Gaussian field:** For every $s > 0$, as $N \to \infty$, the random field $\theta \mapsto \log\det(I - e^{-i\theta} U_N)$ converges in distribution in $H^{-s}(S^1)$ to $X$.
2. **Logarithmic marginal covariance and conjugate cross-covariance:** The real part $h_1 := \operatorname{Re} X$ and imaginary part $h_2 := \operatorname{Im} X$ are centered 1D log-correlated Gaussian fields on $S^1$ with identical marginal covariance kernel

    $$
    \mathbb{E}\bigl[h_1(\theta) h_1(\phi)\bigr] = \mathbb{E}\bigl[h_2(\theta) h_2(\phi)\bigr] = \frac{1}{2} \sum_{k=1}^\infty \frac{\cos(k(\theta - \phi))}{k} = -\frac{1}{2} \log\bigl|e^{i\theta} - e^{i\phi}\bigr|, \qquad \theta \ne \phi \pmod{2\pi}.
    $$

    Because $X$ carries only the modes $e^{-ik\theta}$ ($k \ge 1$), under the standard periodic Hilbert-transform convention ($H\cos(k\theta) = \sin(k\theta)$) one has $h_2 = -H h_1$ with cross-covariance $\mathbb{E}[h_1(\theta) h_2(\phi)] = \frac{1}{2}\sum_{k=1}^\infty \frac{\sin(k(\theta - \phi))}{k} = \frac{\pi - ((\theta - \phi) \bmod 2\pi)}{4}$ for $\theta \ne \phi \pmod{2\pi}$. At finite $N$, for any fixed angle $\theta$, the normalized real and imaginary parts of $\log\det(I - e^{-i\theta} U_N)$ are asymptotically independent (Hughes–Keating–O'Connell), whereas the limiting fields $h_1$ and $h_2$ are not independent as processes. The rescaled field $\sqrt{2}\, h_1$ has the unit-coefficient logarithmic covariance kernel $\log|e^{i\theta} - e^{i\phi}|^{-1}$.

## Depends on

- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Sources

- C. P. Hughes, J. P. Keating, and N. O'Connell, *On the characteristic polynomial of a random unitary matrix*, Comm. Math. Phys. 220 (2001), no. 2, 429–451, [DOI](https://doi.org/10.1007/s002200100453), Section 2, Theorem 2.1.
- P. Diaconis and M. Shahshahani, *On the eigenvalues of random matrices*, J. Appl. Probab. 31A (1994), 49–62, [DOI](https://doi.org/10.2307/3214948), Theorem 2 (exact Gaussian moments of $\operatorname{tr}(U_N^k)$).
