# The detuned product: convergence, bound on the strip, and the odd combination

Let $c \ge 40$, $c' = c - 1$, $x_* = \operatorname{arsinh}(1) / \pi$, and let $N(x) = \frac{2}{3 \pi} \int_{x_*}^x \operatorname{arcosh}(\sinh(\pi s)) \, ds$ for $x \ge x_*$ be the [site count](strip-potential-and-zero-law.md). For complex $\zeta$ put

$$
T_\zeta(b) = \tanh \Bigl( \frac{\pi (b - \zeta)}{2} \Bigr) \tanh \Bigl( \frac{\pi (b + \zeta)}{2} \Bigr) .
$$

1. For every integer $n \ge 1$ there is exactly one $\chi_n > x_*$ with $c' N(\chi_n) = n - \frac14$. The sequence $(\chi_n)$ increases to infinity, and $\chi_{n+1} - \chi_n < \frac32$. So $\epsilon_n = (\chi_{n+1} - \chi_n) / 4$ satisfies $0 < \epsilon_n < \frac38$.
2. The product

    $$
    B(b) = T_{\chi_2}(b) \prod_{n \ge 3} T_{\chi_n + i \epsilon_n}(b) \, T_{\chi_n - i \epsilon_n}(b)
    $$

    converges absolutely and locally uniformly on $\{ |\operatorname{Im} b| < \frac58 \}$ to a holomorphic function. It is even, real for real $b$, and $|B(b)| \le 1$ for $|\operatorname{Im} b| \le \frac12$.
3. Let $h_0(b) = \operatorname{sech}^2(\pi b / 2) B(b)$. Then $|h_0(b)| \le 4 e^{- \pi |\operatorname{Re} b|}$ for $|\operatorname{Im} b| \le \frac12$. As a function of $t = c' b^2 / 3$, $h_0$ is integrable on $(0, \infty)$, and so is its [planar radial transform](radial-j0-transform.md) $\widehat h_0$. The transform of $\widehat h_0$ is $h_0$. So $g = (h_0 - \widehat h_0) / 2$ satisfies $\widehat g = - g$.

## Depends on

- [The slit-strip extremal potential and zero law](strip-potential-and-zero-law.md), for the site count
- [Planar radial Fourier transform in the shifted-dimension variable](radial-j0-transform.md)

## Proof depends on

- [Planar radial Fourier transform in the shifted-dimension variable](radial-j0-transform.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Hadamard three-lines inequality in a normed complex space](../../../Analysis/banach-spaces/interpolation-of-banach-couples/complex-interpolation/three-lines.md), for the bound on the strip
- [Cauchy's estimate for derivatives](../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md), for the decay of the derivatives
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [A summable majorant for the deviations of factors](../../../Analysis/sequences-and-series/convergence/uniform-convergence/local-uniform-convergence-of-products-near-one/a-summable-majorant-for-the-deviations-of-factor.md)
- [Fourier transform on the Schwartz space](../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Expansion

A good expansion bounds the spacing of the numbers $\chi_n$ from the growth of the site count, and shows that all finite partial products have modulus $1$ on the lines $\operatorname{Im} b = \pm \frac12$.

## Sources

- ATLAS, [The slit-strip extremal potential and zero law](strip-potential-and-zero-law.md), for the site count only. The statements and their proofs are derived here.
