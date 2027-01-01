# Shiga-Watanabe additivity of squared Bessel processes

Independent squared Bessel processes add: dimensions and initial values sum, which makes squared Bessel laws a two-parameter convolution semigroup.

**Theorem (Shiga–Watanabe additivity).** For $\delta\ge0$ and $x\ge0$ let $Q^\delta_x$ be the law on $C([0,\infty);[0,\infty))$ of the unique strong solution of $dZ_t=\delta\,dt+2\sqrt{|Z_t|}\,dB_t$, $Z_0=x$, the squared Bessel process of dimension $\delta$. Then for all $\delta,\delta'\ge0$ and $x,x'\ge0$,

$$Q^\delta_x*Q^{\delta'}_{x'}=Q^{\delta+\delta'}_{x+x'},$$

that is, if $Z$ and $Z'$ are independent with laws $Q^\delta_x$ and $Q^{\delta'}_{x'}$, then $Z+Z'$ has law $Q^{\delta+\delta'}_{x+x'}$. Moreover, $\mathbb E^{Q^\delta_x}\bigl[e^{-\lambda Z_t}\bigr]=(1+2\lambda t)^{-\delta/2}\exp\bigl(-\lambda x/(1+2\lambda t)\bigr)$ for all $\lambda,t\ge0$.

## Expansion

Prove existence and pathwise uniqueness for the squared Bessel equation by the Yamada-Watanabe criterion for square-root diffusion coefficients. Show that Z + Z' is a weak solution of the squared Bessel equation with summed parameters by building a Brownian motion from the two driving noises through Levy's characterization. Conclude by uniqueness in law; compute the Laplace transform from the corresponding Riccati equation as a consistency check.

## Depends on

- [Second Ray–Knight theorem for Brownian local time at inverse local time](../brownian-local-time-and-excursions/ray-knight-second-theorem.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)

## Proof depends on

- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Lévy's characterization of multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)

## Sources

- T. Shiga and S. Watanabe, Bessel diffusions as a one-parameter family of diffusion processes, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 27 (1973), 37-46, <https://doi.org/10.1007/BF00736006>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter XI, Theorem 1.2, <https://doi.org/10.1007/978-3-662-06400-9>.
