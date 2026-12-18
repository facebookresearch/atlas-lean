# Cyclical monotonicity of finite-cost optimal couplings

Let $X$ and $Y$ be Polish spaces with Borel probability measures $\mu$ and $\nu$,
respectively. Let $c : X \times Y \to [0,\infty]$ be Borel measurable. Suppose
$\pi$ is a coupling of $\mu$ and $\nu$ that minimizes $\int c\,d\pi$ among all
such couplings and that this integral is finite.

Then there is a Borel set $\Gamma \subseteq X \times Y$ with $\pi(\Gamma)=1$
that is $c$-cyclically monotone: for every integer $n \ge 1$ and every list
$(x_1,y_1),\ldots,(x_n,y_n)$ in $\Gamma$, with $y_{n+1}=y_1$,

$$
\sum_{i=1}^n c(x_i,y_i) \le \sum_{i=1}^n c(x_i,y_{i+1}).
$$

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [Kantorovich cost](../../monge-kantorovich-existence-theorem/kantorovich-cost.md)
- [$c$-cyclical monotonicity of transport plan supports](../../geometric-and-dynamic-optimal-transport/c-cyclical-monotonicity.md) (the finite-valued convention, here allowing infinite costs)

## Proof depends on

- [A dichotomy for subsets of finite products of a probability space](../left-curtain-martingale-coupling/dichotomy-for-subsets-of-finite-products.md)

## Sources

- M. Beiglböck, M. Goldstern, G. Maresch and W. Schachermayer, [*Optimal and Better Transport Plans*](https://arxiv.org/pdf/0802.0646v2), Journal of Functional Analysis 256 (2009), 1907–1927, Definition 1.1 and Theorem 1(a), p. 2 of arXiv:0802.0646v2; proof in §2, pp. 11–13.
