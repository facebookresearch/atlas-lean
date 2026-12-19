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

## Remarks

The source's claims beyond the statement above. Beiglböck and Juillet state
a splitting bound for classical transport in §7.2, Theorem 7.2, p. 40 of
arXiv:1208.1509v2 (not read; unverified). The cited passage states the bound
without a proof (not read; unverified). It is recorded here as their claim, not as a conclusion of
the cyclical monotonicity theorem.

In their setting, $\mu,\nu$ are Borel probabilities on $\mathbb R$ with finite
first moments. The cost $h(y-x)$ has a lower bound $f(x)+g(y)$ with $f$ and
$g$ integrable under $\mu$ and $\nu$, respectively. The function
$h:\mathbb R\to\mathbb R$ is twice continuously differentiable and each
level set of $h'$ has at most $k$ points for a fixed integer $k\ge 1$.
The infimum of the cost over all couplings, with no martingale constraint,
is finite.

The authors' claim is that every coupling attaining this infimum admits
conditional laws $\pi_x$ of the second coordinate given the first such that
$|\operatorname{supp}(\pi_x)|\le k$ at every $x$ with $\mu(\{x\})=0$.
For atomless $\mu$ they state the bound for $\mu$-almost every $x$ for any
version of the disintegration.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [Kantorovich cost](../../monge-kantorovich-existence-theorem/kantorovich-cost.md)
- [$c$-cyclical monotonicity of transport plan supports](../../geometric-and-dynamic-optimal-transport/c-cyclical-monotonicity.md) (the finite-valued convention, here allowing infinite costs)

## Proof depends on

- [A dichotomy for subsets of finite products of a probability space](../left-curtain-martingale-coupling/dichotomy-for-subsets-of-finite-products.md)

## Sources

- M. Beiglböck, M. Goldstern, G. Maresch and W. Schachermayer, [*Optimal and Better Transport Plans*](https://arxiv.org/pdf/0802.0646v2), Journal of Functional Analysis 256 (2009), 1907–1927, Definition 1.1 and Theorem 1(a), p. 2 of arXiv:0802.0646v2; proof in §2, pp. 11–13.
- M. Beiglböck and N. Juillet, [*On a problem of optimal transport under marginal martingale constraints*](https://arxiv.org/pdf/1208.1509v2), The Annals of Probability 44 (2016), 42–106, §1.1, problem (1), pp. 1–2, and §7.2, Theorem 7.2, p. 40 of the arXiv:1208.1509v2 reprint (not read; unverified).
