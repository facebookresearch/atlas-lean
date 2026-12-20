# Arcsine distribution on the unit interval

The standard arcsine distribution is the $\operatorname{Beta}(1/2, 1/2)$ probability measure on $[0, 1]$ with U-shaped density $(\pi \sqrt{x(1-x)})^{-1}$ and cumulative distribution function $\frac{2}{\pi}\arcsin(\sqrt{x})$.

The **standard arcsine distribution** $\mu_{\mathrm{arcsin}}$ on $[0, 1]$ is the absolutely continuous probability measure with respect to Lebesgue measure having probability density function

$$
f_{\mathrm{arcsin}}(x) = \frac{1}{\pi \sqrt{x(1 - x)}} \qquad (0 < x < 1),
$$

and zero outside $(0, 1)$. Its cumulative distribution function is

$$
F_{\mathrm{arcsin}}(x) = \begin{cases} 0, & x \le 0, \\ \dfrac{2}{\pi} \arcsin(\sqrt{x}), & 0 < x < 1, \\ 1, & x \ge 1. \end{cases}
$$

It coincides with the Beta distribution $\operatorname{Beta}(\tfrac{1}{2}, \tfrac{1}{2})$.

## Depends on

- [Beta density integrates to one](../../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)

## Proof depends on

- [Beta density integrates to one](../../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter III, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+1%2C+3rd+Edition-p-9780471257080).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and Probabilistic Mathematics 30, Cambridge University Press (2010), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511750489).
