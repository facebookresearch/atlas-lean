# Total variation for Gaussian white noise with common diffusion

Let $\varepsilon>0$ and let $\sigma:[0,1]\to[m,b]$ be Borel, where $0<m\le b<\infty$. For $u\in L^2([0,1])$, let $P_u$ be the law on the continuous real paths starting at zero, with their Borel sigma-algebra, of the process

$$
Z_t=\int_0^t u(s)\,ds+\varepsilon\int_0^t\sigma(s)\,dW_s,\qquad 0\le t\le1,
$$

where $W$ is standard Brownian motion. For all $f,g\in L^2([0,1])$, put $D=\varepsilon^{-1}\|(f-g)/\sigma\|_{L^2([0,1])}$. Writing $\Phi$ for the standard normal distribution function and $\|P-Q\|_{\mathrm{TV}}=\sup_A |P(A)-Q(A)|$ over Borel events $A$, one has

$$
\|P_f-P_g\|_{\mathrm{TV}}=2\Phi(D/2)-1\le\frac{D}{\sqrt{2\pi}}.
$$

## Proof sketch

If $D=0$, the integrated drifts agree and the two path laws coincide. Otherwise, the Cameron–Martin change of drift gives log likelihood ratio $DU-D^2/2$, where $U$ is the stochastic integral under $P_g$ of $(f-g)/(\varepsilon D\sigma)$ against the noise Brownian motion recovered from the path with drift $g$. Its law is $N(0,1)$ under $P_g$ and $N(D,1)$ under $P_f$. The event on which the likelihood ratio exceeds one is $\{U>D/2\}$, so the total variation distance is the difference of its probabilities under the two laws. Integrating the standard normal density over $[-D/2,D/2]$ gives the bound.

## Depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Proof depends on

- The Cameron–Martin likelihood ratio for deterministic square-integrable shifts of Brownian motion.

## Sources

- L. D. Brown and M. G. Low, [Asymptotic equivalence of nonparametric regression and white noise](https://doi.org/10.1214/aos/1032181159), *Annals of Statistics* 24 (1996), 2384–2398, Section 2, equations (2.1)–(2.2), p. 2387. The paper uses the $L^1$ distance, which is twice the total variation convention used here.
