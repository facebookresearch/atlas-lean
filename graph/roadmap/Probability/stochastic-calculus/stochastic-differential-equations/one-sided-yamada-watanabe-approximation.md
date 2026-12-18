# One-sided Yamada–Watanabe approximation

Let $1=a_0>a_1>\cdots>0$ tend to zero. For $n\ge1$ let $q_n:\mathbb R\to[0,\infty)$ be continuous, supported in $(a_n,a_{n-1})$ and of integral one. Use oriented integrals to set

$$
F_n(x)=\int_0^x\left(\int_0^y q_n(z)\,dz\right)dy\qquad(x\in\mathbb R).
$$

Then $F_n$ is twice continuously differentiable, vanishes for $x\le0$ and satisfies

$$
0\le F_n'(x)\le1,\qquad F_n''(x)=q_n(x).
$$

For every $x\in\mathbb R$, $F_n(x)$ increases to $x^+=\max(x,0)$ as $n\to\infty$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

- Z. Fu and Z. Li, [*Stochastic equations of non-negative processes with jumps*](https://doi.org/10.1016/j.spa.2009.11.005), Stochastic Processes and their Applications 120 (2010), 306–330. In the [author manuscript](https://arxiv.org/pdf/0802.0933v1), see the proof of Theorem 5.4, (5.2) and the stopped formula on p. 21, with the unit-mass functions constructed in the proof of Theorem 3.2 on p. 13. The upper limit in (5.2) is $x$, not $|x|$.
