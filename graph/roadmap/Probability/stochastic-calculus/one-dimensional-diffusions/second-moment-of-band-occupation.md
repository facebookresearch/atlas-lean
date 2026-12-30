# Second moment and variance of band occupation

Let $X$ be a regular diffusion without interior killing on $(a,b)$, with
continuous drift and continuous positive infinitesimal variance there.
Assume finite scale limits and accessible endpoints. For $a<c\le d<b$ let
$A$ be the time spent in $[c,d]$ before the first exit from $(a,b)$.
Write $\mathbb E_p$ and $\operatorname{Var}_p$ for expectation and variance
when $X_0=p\in(a,b)$. Set

$$u(x)=\int_c^d G_{a,b}(x,\eta)\,d\eta,\qquad a<x<b.$$

Then

$$\mathbb E_p[A^2]=2\int_c^d G_{a,b}(p,\xi)u(\xi)\,d\xi<\infty,
\qquad \operatorname{Var}_p(A)=\mathbb E_p[A^2]-u(p)^2.$$

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Mean occupation time of a frequency band](mean-band-occupation.md)

## Proof depends on

- [Moment recursion for additive path functionals](kac-maruyama-kimura-moment-recursion.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

- The second-moment formula on $(a,b)$ with inner mean $u(\xi)$.
- Finiteness of the second moment for every interior band.
- The variance formula for band occupation.

## Sources

The reference gives the Green function convention. The band moment formulas
are derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
