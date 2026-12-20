# Rescaling a shifted power integral of ladder renewal growth

Let $0<b<1$, $A>0$, and $q>1+b$ be real numbers. Let $U:[0,\infty)\to[0,\infty)$ be Borel measurable, bounded on every compact interval, and satisfy $U(y)/y^b\to A$ as $y\to\infty$. For every real $\delta>0$ the Lebesgue integral below is finite, and

$$
\lim_{\delta\to\infty}\delta^{q-1-b}\int_0^\infty\frac{U(y)}{(\delta+y)^q}\,dy=A\int_0^\infty\frac{s^b}{(1+s)^q}\,ds=A\frac{\Gamma(1+b)\Gamma(q-1-b)}{\Gamma(q)}.
$$

Here $\Gamma$ is Euler's gamma function. There is a constant $C>0$ such that the rescaled integrand satisfies

$$
0\le\frac{\delta^{-b}U(\delta s)}{(1+s)^q}\le C(1+s)^{b-q}\qquad(\delta\ge1,\ s\ge0).
$$

## Proof

Local boundedness and the asymptotic give $U(y)\le C(1+y)^b$ for every $y\ge0$. For fixed $\delta>0$, the original integrand is bounded near zero and dominated at infinity by a constant times $y^{b-q}$, which is integrable there. After $y=\delta s$, the bound follows from $\delta^{-1}+s\le1+s$ for $\delta\ge1$. The rescaled integrand converges pointwise for $s>0$ to $As^b/(1+s)^q$. The majorant is bounded at zero and integrable at infinity because $b-q<-1$. Dominated convergence gives the limit, and the substitution $t=s/(1+s)$ gives the beta integral with arguments $1+b$ and $q-1-b$, both strictly positive.

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [The beta integral in terms of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-beta-relation.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/pdf/1405.1222v2), §III.B, Eqs. (45) and (48), pp. 16–17, and §IV.A.1, Eq. (72), p. 21. The lemma isolates the rescaling and beta evaluation in those calculations and supplies the domination bound.
