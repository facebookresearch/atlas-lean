# Lytova-Pastur CLT for linear eigenvalue statistics of Wigner matrices

For Wigner matrices with independent entries, the centred trace of a smooth function of the matrix converges, without normalization, to a Gaussian whose variance has a universal part plus a fourth-cumulant correction.

**Theorem (Lytova and Pastur).** Let $M_n=n^{-1/2}W_n$, where $W_n=(w_{jk})$ is a real symmetric $n\times n$ matrix with independent entries $w_{jk}$, $j\le k$, satisfying $Ew_{jk}=0$, $Ew_{jk}^2=1+\delta_{jk}$, third and fourth moments $Ew_{jk}^3=\mu_3$ and $Ew_{jk}^4=\mu_4$ not depending on $j,k,n$, and the Lindeberg-type condition

$$
\lim_{n\to\infty}\frac{1}{n^2}\sum_{j,k=1}^nE\Big[w_{jk}^4\,\mathbf 1\big\{|w_{jk}|>\tau\sqrt n\big\}\Big]=0\qquad\text{for every }\tau>0 .
$$

Let $\kappa_4=\mu_4-3$ and let $f:\mathbb{R}\to\mathbb{R}$ satisfy $\int(1+|k|)^5|\hat f(k)|\,dk<\infty$. Then $\operatorname{Tr}f(M_n)-E\operatorname{Tr}f(M_n)$ converges in distribution to a centred Gaussian with variance $V_{\mathrm{GOE}}[f]+\kappa_4W[f]$, where

$$
V_{\mathrm{GOE}}[f]=\frac{1}{2\pi^2}\int_{-2}^2\int_{-2}^2\Big(\frac{f(x)-f(y)}{x-y}\Big)^2\frac{4-xy}{\sqrt{4-x^2}\sqrt{4-y^2}}\,dx\,dy,
$$

$$
W[f]=\frac{1}{2\pi^2}\Big(\int_{-2}^2f(x)\frac{2-x^2}{\sqrt{4-x^2}}\,dx\Big)^2 .
$$

No normalization by $n$ is needed. For example $W[x^2]=2$, matching the fourth-cumulant term in the direct variance of $\operatorname{Tr}M_n^2$.

## Expansion

Represent $\operatorname{Tr}f(M_n)=\int\hat f(k)\operatorname{Tr}e^{ikM_n}dk$ and study the characteristic function $Z_n(x)=E e^{ix(\operatorname{Tr}f-E\operatorname{Tr}f)}$ through the Duhamel formula and a decoupling (cumulant expansion) formula for $E[w_{jk}\Phi(W)]$, which yields a linear differential equation $Z_n'(x)=-xV_nZ_n(x)+o(1)$ with $V_n\to V_{\mathrm{GOE}}+\kappa_4W$. The smoothness assumption controls the Fourier integrals uniformly. Pages needed: the decoupling formula for independent entries, variance asymptotics of $\operatorname{Tr}e^{ikM_n}$ and the Duhamel identity.

## Depends on

- [Wigner's semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md)
- [Concentration of linear spectral statistics](../../high-dimensional-probability/wigner-s-semicircle-law/concentration-trace-lipschitz.md)

## Proof depends on

- [Wigner's semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md)
- [Concentration of linear spectral statistics](../../high-dimensional-probability/wigner-s-semicircle-law/concentration-trace-lipschitz.md)
- [Empirical spectral measure of a Hermitian matrix](../../high-dimensional-probability/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)

## Sources

- A. Lytova and L. Pastur, Central limit theorem for linear eigenvalue statistics of random matrices with independent entries, Annals of Probability 37(5) (2009), 1778-1840, Theorem 3.6 with conditions (3.38), (3.40), (3.56) and variance formula (3.92) (numbering of arXiv:0809.4698v2), <https://doi.org/10.1214/09-AOP452>
