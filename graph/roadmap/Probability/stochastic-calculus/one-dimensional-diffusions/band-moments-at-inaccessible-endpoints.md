# Band occupation moments at inaccessible endpoints

Let $X$ be a regular diffusion on a real interval $(a,b)$ with no interior
killing, continuous drift and continuous positive infinitesimal variance
there. Start it at $p\in(a,b)$ and let $T^*$ be its first exit time, with
$\inf\varnothing=\infty$. Suppose at least one endpoint is inaccessible.
No finite scale limit is required at that endpoint.

Fix $a<c\le d<b$. Take $a_n\downarrow a$ and $b_n\uparrow b$ with
$a<a_n<\min\{c,p\}$ and $\max\{d,p\}<b_n<b$ for every $n$.
Let $T_n$ be the first exit from $(a_n,b_n)$ and put

$$A(t)=\int_0^t\mathbf 1_{[c,d]}(X_s)\,ds,\qquad 0\le t\le T^*.$$

For every integer $k\ge1$,

$$\mathbb E_p[A(T_n)^k]\uparrow\mathbb E_p[A(T^*)^k]\quad\text{in }[0,\infty].$$

In particular, the first and second moments are the limits of the
[band mean](mean-band-occupation.md) and the formula in
[Second moment of time spent in an interior band](second-moment-of-time-spent-in-an-interior-band.md)
computed with $G_{a_n,b_n}$, even when $G_{a,b}$ would involve infinite
scale values.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Hitting times of closed sets by continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Proof depends on

- [Mean occupation time of a frequency band](mean-band-occupation.md)
- [Second moment of time spent in an interior band](second-moment-of-time-spent-in-an-interior-band.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

- Almost sure convergence $T_n\uparrow T^*$ along an interior exhaustion.
- Convergence of each positive integer moment of band occupation, with infinite limits allowed.

## Sources

The stopping interval convention is from the following reference. The moment
limit is derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
