# One-sided Yamada–Watanabe approximation

Let $h:[0,\infty)\to[0,\infty)$ be strictly increasing, with $h(0)=0$ and $\int_{(0,\varepsilon]}h(u)^{-2}\,du=\infty$ for every $\varepsilon>0$. Take the intervals and kernels of the unit-mass kernel lemma for $h$: the sequence $1=a_0>a_1>\cdots>0$ tends to zero, and for $n\ge1$ the continuous function $q_n:\mathbb R\to[0,\infty)$ has support contained in $(a_n,a_{n-1})$ and satisfies

$$
\int_{a_n}^{a_{n-1}}h(u)^{-2}\,du=n,\qquad
\int_{a_n}^{a_{n-1}}q_n(u)\,du=1,\qquad
q_n(u)\le\frac{2}{n h(u)^2}\quad(a_n<u<a_{n-1}).
$$

All integrals use Lebesgue measure on the real line. Use oriented interval integrals to set

$$
F_n(x)=\int_0^x\left(\int_0^y q_n(z)\,dz\right)dy\qquad(x\in\mathbb R).
$$

Then $F_n$ is twice continuously differentiable, vanishes for $x\le0$ and satisfies

$$
0\le F_n'(x)\le1,\qquad F_n''(x)=q_n(x).
$$

For every $x\in\mathbb R$, $F_n(x)$ increases to $x^+=\max(x,0)$ as $n\to\infty$.

## Depends on

- [Unit-mass kernels for an increasing diffusion modulus](unit-mass-kernels-for-an-increasing-modulus.md)
- [Convergence to a real limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Squeeze theorem for limits in an order topology](../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)

## Sources

- Z. Fu and Z. Li, [*Stochastic equations of non-negative processes with jumps*](https://doi.org/10.1016/j.spa.2009.11.005), Stochastic Processes and their Applications 120 (2010), 306–330. In the [author manuscript](https://arxiv.org/pdf/0802.0933v1), see the proof of Theorem 5.4, (5.2) and the stopped formula on p. 21, with the unit-mass functions constructed in the proof of Theorem 3.2 on p. 13. The upper limit in (5.2) is $x$, not $|x|$.
