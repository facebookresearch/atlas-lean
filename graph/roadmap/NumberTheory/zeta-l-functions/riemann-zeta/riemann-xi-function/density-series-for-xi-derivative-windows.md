# The density series for windows on the zeros of the xi derivative

For $j\ge1$ put $a_j=\dfrac{2\cdot4^j(j-1)!}{(2j)!}$, and for real $s$ let

$$
D_1(s)=s-4s^2+\sum_{j\ge1}a_js^{2j+1} .
$$

This is the density series in the [moments of the xi-derivative windows](xi-derivative-window-moments-and-transfer.md).

1. $a_1=4$ and $a_{j+1}=\dfrac{2j}{(j+1)(2j+1)}\,a_j$ for $j\ge1$, so $0<a_j\le4/j!$. Hence the series converges absolutely for every real, and also for every complex, $s$, uniformly on bounded sets.
2. For $0\le s\le1$ and every integer $m\ge1$

    $$
    0\le\sum_{j>m}a_js^{2j+1}\le\frac{m+2}{m+1}\,a_{m+1}s^{2m+3} .
    $$

3. For every real $s$

    $$
    D_1(s)=s-4s^2+8s\int_0^se^{x^2}\int_0^xe^{-u^2}\,du\,dx .
    $$

## Depends on

None; the definition uses only powers of a number with explicit rational coefficients.

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for item 1
- [Real power series differentiated term by term](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md), for item 3
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for item 3
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the derivative of $x\mapsto\int_0^xe^{-u^2}\,du$ in item 3, with oriented integrals for negative $x$
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md), for the tail bound in item 2

## Expansion

Compare the series with the form factor in the article cited below.

## Sources

- D. W. Farmer, S. M. Gonek and Y. Lee, *Pair correlation of the zeros of the derivative of the Riemann ξ-function*, Journal of the London Mathematical Society (2) 90 (2014), 241–269 (not read; unverified): background, for a series of this kind.
- The three items and their proofs are derived here.
