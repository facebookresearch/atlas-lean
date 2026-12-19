# Thorin's theorem on infinite divisibility of the lognormal law

The lognormal distribution is a generalized gamma convolution, hence infinitely divisible, even though its moment generating function is infinite on the positive half-line.

**Theorem (Thorin).** For $m\in\mathbb{R}$ and $s>0$ let $\mu_{m,s}$ be the lognormal distribution, the law of $e^{Z}$ with $Z\sim N(m,s^2)$. Then $\mu_{m,s}$ belongs to the class of generalized gamma convolutions: its Laplace transform has the form

$$
\int_0^\infty e^{-ux}\,\mu_{m,s}(dx)=\exp\Big(-au-\int_{(0,\infty)}\log\Big(1+\frac{u}{t}\Big)U(dt)\Big),\qquad u\ge0,
$$

for some $a\ge0$ and a nonnegative measure $U$ on $(0,\infty)$ with $\int_{(0,1]}|\log t|\,U(dt)<\infty$ and $\int_{(1,\infty)}t^{-1}\,U(dt)<\infty$, so $\mu_{m,s}$ is a weak limit of finite convolutions of gamma distributions. In particular $\mu_{m,s}$ is infinitely divisible.

## Expansion

Thorin's criterion characterizes generalized gamma convolutions through hyperbolic complete monotonicity or through analytic continuation properties of the Laplace transform; the proof shows that the lognormal density satisfies this criterion by an explicit analysis of an integral representation of its Laplace transform in the cut plane. Infinite divisibility then follows because each gamma law is infinitely divisible and the class is closed under convolution and weak limits. Pages needed: gamma laws as infinitely divisible, the definition of generalized gamma convolutions and Thorin's analytic criterion.

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Infinite divisibility is closed under convolution](../infinitely-divisible-distributions/conv.md)

## Sources

- O. Thorin, On the infinite divisibility of the lognormal distribution, Scandinavian Actuarial Journal 1977(3) (1977), 121-148, main theorem, <https://doi.org/10.1080/03461238.1977.10405635>
