# Hairer’s periodic KPZ normalization and Fourier cutoff

Use $\mathbb S^1=\mathbb R/(2\pi\mathbb Z)$, the Laplacian $\partial_x^2$, and a fixed coupling $\lambda>0$. On a probability space $(\Omega,\mathcal F,\mathbb P)$, take real centered space-time white noise $\xi$ on $\mathbb R\times\mathbb S^1$, with covariance $4\pi\delta(x-y)\delta(t-s)$ relative to ordinary time and circle Lebesgue measure. In the Fourier convention $u(x)=\sum_{k\in\mathbb Z}u_ke^{ikx}$, the modes satisfy $\xi_{-k}=\overline{\xi_k}$ and $\mathbb E[\xi_k(s)\xi_\ell(t)]=2\delta_{k,-\ell}\delta(t-s)$ in the sense of distributions. Write $\Pi_0$ for spatial averaging and $\Pi_0^\perp=1-\Pi_0$.

For a nonnegative even smooth compactly supported $\varphi$ that is nonincreasing on $[0,\infty)$ and satisfies $\varphi(0)=1$, set $\xi_{\varepsilon,k}=\varphi(\varepsilon k)\xi_k$. For the periodic Cole–Hopf solution with initial height $h_0$, let $W$ denote the time integral on $[0,\infty)$ of the uncut noise $\xi$, with its corresponding covariance, and use the positive Itô mild solution of

$$
dZ=\partial_x^2 Z\,dt+\lambda Z\,dW,\qquad Z(0,x)=e^{\lambda h_0(x)}.
$$

Then the Cole–Hopf height is $\mathcal S_{\rm CH}(h_0,\omega)(t,x)=\lambda^{-1}\log Z(t,x)$. This is the periodic, rescaled convention; the real-line convention for the [Cole–Hopf transform](../cole-hopf-solution-of-the-kpz-equation.md) uses different coefficients.

## Depends on

- [Space-time white noise](../space-time-white-noise-and-walsh-integral.md) (Gaussian white-noise convention)
- [The Walsh stochastic integral against space-time white noise](../walsh-stochastic-integral.md) (space-time stochastic integration for the Itô mild formulation)
- [Cole–Hopf solution of the 1D KPZ equation](../cole-hopf-solution-of-the-kpz-equation.md) (transform convention before periodic rescaling)

## Proof depends on

None.

## Expansion

State the existence and uniqueness of the positive Itô mild solution of $dZ=\partial_x^2Z\,dt+\lambda Z\,dW$ on $\mathbb S^1$ with $Z(0)=e^{\lambda h_0}$ for continuous $h_0$, in this normalization, which the definition of $\mathcal S_{\rm CH}$ uses; its noise and stochastic integral are the circle versions of the linked real-line white noise and Walsh integral. Hairer quotes this solution theory as well known from the Da Prato–Zabczyk monograph (p. 562); the expansion needs a settling source for both uniqueness and positivity on the circle.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), (1)–(2), pp. 560–561, (3)–(4), p. 562, §1.1, pp. 569–570, and §2 before (15), p. 571.
