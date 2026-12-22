# Sine coefficients of a string plucked at its midpoint

A string of length $2$ is raised to height $1/10$ at its midpoint. The initial profile is $f(x)=x/10$ for $0\le x\le 1$ and $f(x)=(2-x)/10$ for $1\le x\le 2$.

For every positive integer $n$, put $k_n=n\pi/2$. The Fourier sine coefficient of $f$ is

$$
\begin{aligned}
c_n &= \int_0^1 \frac{x}{10}\sin(k_n x)\,dx
      +\int_1^2 \frac{2-x}{10}\sin(k_n x)\,dx \\
    &= \frac{4}{5n^2\pi^2}\sin\!\left(\frac{n\pi}{2}\right).
\end{aligned}
$$

Thus $c_{2j}=0$ and $c_{2j-1}=4(-1)^{j+1}/(5(2j-1)^2\pi^2)$ for every integer $j\ge 1$.

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md). The integrals use ordinary length measure. For length $L=2$ the normalization factor $2/L$ equals $1$.

## Proof depends on

- [The interval integral of the product rule](../../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md). Use the linear profile and $-\cos(k_n x)/k_n$ on each half separately. The two boundary terms at the midpoint cancel because the heights agree there.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §4.7, Theorem 4.7.1 and Example 4.7.1, pp. 245–247. Figure 4.21 gives the profile. The example gives the sine series and its odd terms on p. 247 and leaves the integration to the reader.
