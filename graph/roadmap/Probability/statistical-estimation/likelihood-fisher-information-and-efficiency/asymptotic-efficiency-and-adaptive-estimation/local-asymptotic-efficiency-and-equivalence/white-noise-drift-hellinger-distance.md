# Hellinger distance between white-noise drifts

Let $g_1,g_2\in L^2([0,1],dx)$ for Lebesgue measure $dx$, and let $\sigma>0$. For $i\in\{1,2\}$, let $P_i$ be the law on $C([0,1],\mathbb R)$, with the Borel sigma-algebra of the uniform norm, of

$$
Y_i(t)=\int_0^t g_i(u)\,du+\sigma W(t),\qquad 0\le t\le1,
$$

where $W$ is standard Brownian motion starting at zero. Use the squared Hellinger distance $H^2(P_1,P_2)=\int(\sqrt{dP_1/d\nu}-\sqrt{dP_2/d\nu})^2\,d\nu$ with $\nu=P_1+P_2$. Then

$$
H^2(P_1,P_2)=2\left(1-\exp\left[-\frac{\|g_1-g_2\|_{L^2([0,1])}^2}{8\sigma^2}\right]\right).
$$

## Proof sketch

Set $a=\|g_1-g_2\|_{L^2([0,1])}/\sigma$. If $a=0$, the two laws coincide. Otherwise the log likelihood ratio under $P_2$ has the form $aZ-a^2/2$ for a standard normal variable $Z$. Integrating the square root of that likelihood ratio gives the Hellinger affinity $\exp(-a^2/8)$. Subtracting the affinity from one and doubling gives the stated normalization.

## Depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- The Gaussian shift likelihood formula for a deterministic square-integrable drift and the standard normal exponential moment.

## Sources

- Michael Nussbaum, [Asymptotic equivalence of density estimation and Gaussian white noise](https://doi.org/10.1214/aos/1032181160), *Annals of Statistics* 24 (1996), 2399–2430. §2, equation (23), p. 2408, gives the formula at $\sigma=n^{-1/2}$; multiplying observations by a common nonzero constant changes neither the affinity nor the ratio of drift difference to noise scale.
