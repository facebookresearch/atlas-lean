# Unit ball volume from a radial exponential integral

Let $E$ be a finite-dimensional real normed space with its Borel measurable structure, $\mu$ an additive Haar measure, $d$ the real dimension of $E$ and $p>0$ a real number. The mass of the open unit ball about zero equals $\int_E\exp(-\lVert x\rVert^p)\,d\mu(x)$ divided by $\Gamma(1+d/p)$, interpreted in the extended nonnegative reals by sending a real value $t$ to $\max(t,0)$. Here $\Gamma$ is the gamma function. In dimension zero the ball is the whole singleton space, the integrand is one and the denominator is one.

## Idea

Dilation by a positive factor scales Haar volume by that factor to the power $d$. For $0<t<1$ the strict superlevel set $\{x : \exp(-\|x\|^p)>t\}$ is the open ball of radius $(-\log t)^{1/p}$ (the ordinary level set at that height is the sphere of that radius); it is empty for $t\ge 1$ and all of the space for $t\le 0$. Integrating the volumes of these superlevel sets over $t$ separates the unit-ball mass from a one-variable gamma integral. The formula uses the given Haar measure, not a particular normalization.

## Statements

- [A gamma-normalized integral for the open unit ball](a-gamma-normalized-integral-for-the-open-unit-ba.md)
