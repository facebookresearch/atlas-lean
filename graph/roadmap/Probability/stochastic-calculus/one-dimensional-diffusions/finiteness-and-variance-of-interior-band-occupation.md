# Finiteness and variance of interior band occupation

Let $a<b$ be real and let $X$ be a regular one-dimensional diffusion on $(a,b)$
without interior killing, with generator $Lf=\mu f'+\tfrac12\sigma^2 f''$.
Assume that $\mu$ and $\sigma^2$ are continuous with $\sigma^2>0$ in $(a,b)$,
that both endpoints are accessible, and that the increasing scale function
$S$ has $S'>0$ and finite limits $S(a),S(b)$.

Fix $a<c\le d<b$. Let $T^*=\inf\{t\ge0:X_t\notin(a,b)\}$, with
$\inf\varnothing=\infty$, and put

$$
A=\int_{[0,T^*)}\mathbf 1_{[c,d]}(X_t)\,dt,\qquad
u(x)=\int_c^d G_{a,b}(x,y)\,dy\quad(a<x<b).
$$

Here $G_{a,b}$ is the Green density with respect to Lebesgue measure for exit
from $(a,b)$. It already includes the speed density $m(y)=2/(\sigma^2(y)S'(y))$.
Set

$$
C=\frac{(d-c)(S(b)-S(a))}{4}\max_{y\in[c,d]}m(y).
$$

For every starting point $X_0=p\in(a,b)$ the same bound holds:

$$
\mathbb E_p[A^2]\le 2C^2<\infty,\qquad
\operatorname{Var}_p(A)=2\int_c^d G_{a,b}(p,x)u(x)\,dx-u(p)^2.
$$

The variance is the expectation of $(A-\mathbb E_p A)^2$. The bound uses only
the speed density on the compact interior band, with no boundedness assumption
at either endpoint. If $c=d$, the mean, second moment and variance all vanish.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Mean occupation time of a frequency band](mean-band-occupation.md)
- [Variance of a real random variable](../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)

## Proof depends on

- [Second moment of time spent in an interior band](second-moment-of-time-spent-in-an-interior-band.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), on $[c,d]$.
- [Covariance of occupation integrals under an initial law](covariance-of-occupation-integrals.md), for equal band indicators and a point initial law on the rescaled interval, once the nested integral is finite.
- [Variance as the integral of the squared deviation](../../moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md)

## Expansion

Separate the uniform bound in the starting point from the variance calculation
for the square-integrable occupation time.

## Sources

The reference gives the Green function convention. The band moment formulas
are derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
