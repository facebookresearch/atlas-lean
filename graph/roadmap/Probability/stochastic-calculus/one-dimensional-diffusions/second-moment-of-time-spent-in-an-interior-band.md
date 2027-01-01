# Second moment of time spent in an interior band

Let $a<b$ be real and let $X$ be a regular one-dimensional diffusion on $(a,b)$
without interior killing. Its generator is $Lf=\mu f'+\tfrac12\sigma^2 f''$,
where the drift $\mu$ and infinitesimal variance $\sigma^2$ are continuous and
$\sigma^2>0$ in the interior. Assume both endpoints are accessible and the
increasing scale function $S$ has $S'>0$ and finite limits $S(a),S(b)$.

For $a<c\le d<b$ let $A$ be the time spent in the closed band $[c,d]$ before
first exit:

$$
T^*=\inf\{t\ge0:X_t\notin(a,b)\},\qquad
A=\int_{[0,T^*)}\mathbf 1_{[c,d]}(X_t)\,dt,
$$

with $\inf\varnothing=\infty$. For $x,y\in(a,b)$ write $G_{a,b}$ for the Green
density with respect to Lebesgue measure, including the speed density $m$:

$$
\begin{aligned}
m(y)&=\frac{2}{\sigma^2(y)S'(y)},\\
G_{a,b}(x,y)&=\frac{(S(\min\{x,y\})-S(a))(S(b)-S(\max\{x,y\}))}{S(b)-S(a)}\,m(y),\\
u(x)&=\int_c^d G_{a,b}(x,y)\,dy.
\end{aligned}
$$

For every starting point $X_0=p\in(a,b)$, the second moment satisfies

$$
\mathbb E_p[A^2]=2\int_c^d G_{a,b}(p,x)u(x)\,dx.
$$

This is an identity of nonnegative integrals in $[0,\infty]$, without an
assumption of square integrability. When $c=d$, both sides are zero even if
$p=c$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Mean occupation time of a frequency band](mean-band-occupation.md), for the stopped occupation time and its mean $u$.

## Proof depends on

- [An ordered occupation integral before first exit](ordered-occupation-integral-before-first-exit.md), for the future occupation after the earlier time.
- [Kac's product moment formula before first exit](kac-product-moment-formula-before-first-exit.md), with two copies of the band indicator and a point initial law after mapping $(a,b)$ onto $(0,1)$.
- [Occupation integral before exit from an interval](occupation-integral-before-exit.md), for nonnegative measurable rewards.
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md), with the constant kernel given by Lebesgue measure on the band.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

Identify the two ordered contributions up to first exit and express each in
terms of the interval density for the closed band.

## Sources

The reference gives the Green function convention. The band moment formulas
are derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
