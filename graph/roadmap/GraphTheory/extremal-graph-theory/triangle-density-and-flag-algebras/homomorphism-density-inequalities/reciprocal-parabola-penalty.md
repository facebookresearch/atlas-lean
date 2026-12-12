# A penalty polynomial for the reciprocal parabola region

Let $\ell\ge 2$, let $p\in\mathbb R[x_2,\ldots,x_\ell]$, and let $d$ be its total degree (use $d=0$ for the zero polynomial). Write $\|p\|_1$ for the sum of the absolute values of its coefficients and put $M=100d\|p\|_1$. Set $S=\{1/n:n=1,2,\ldots\}$ and

$$
R=\operatorname{conv}\bigl(\{(0,0)\}\cup\{(s,s^2):s\in S\}\bigr).
$$

Define the polynomial in the coordinates of the pairs $(x_q,y_q)$ by

$$
\bar p(x,y)=p(x)\prod_{q=2}^{\ell}x_q^6 + M\sum_{q=2}^{\ell}(y_q-x_q^2).
$$

There is a tuple of pairs in $R^{\ell-1}$ at which $\bar p<0$ if and only if there is an $x\in S^{\ell-1}$ at which $p(x)<0$.

## Proof sketch

At a reciprocal tuple take $y_q=x_q^2$. The penalty vanishes and the product is positive. Conversely $y_q\ge x_q^2$ throughout $R$, so a negative value is possible only with all $x_q>0$. For a constant polynomial the product alone gives the assertion. Otherwise $M>0$. For each coordinate, decrease $y_q$ to the lower boundary of $R$. On $[1/(r+1),1/r]$ this boundary is the secant line $L$ between the two corresponding points on $y=x^2$.

Minimize the resulting expression over the product of the chosen closed intervals. If a coordinate $x_q$ is interior, the partial derivative there is zero. The derivative of the first term in that coordinate has absolute value at most $7d\|p\|_1 x_q^5\le M/(12r^5)$. Thus $|L'(x_q)-2x_q|\le 1/(12r^5)$, so $x_q$ is within $1/(24r^5)$ of the interval midpoint. The gap $L(x_q)-x_q^2$ is the product of the two distances to the endpoints; it is greater than $1/(18r^4)$ at such a point. That penalty alone is larger than the possible negative contribution, whose magnitude is at most $M/(100r^6)$. Hence a negative minimum must be at endpoints in every coordinate, where $\bar p$ and $p$ have the same sign.

## Proof depends on

- [The region bounded by reciprocal parabola secants](reciprocal-parabola-region.md), for the lower boundary and the bound $y\ge x^2$.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 5, 9, 12–14: the compact convex region in §1.1.1 and Definition 2.13, then Lemma 2.22 and Appendix A.
