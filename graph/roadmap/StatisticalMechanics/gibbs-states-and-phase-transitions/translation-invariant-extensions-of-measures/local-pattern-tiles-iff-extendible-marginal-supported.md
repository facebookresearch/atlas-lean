# A local pattern set tiles iff an extendible marginal is supported on it

Let $\Omega$ be finite, let $B=\{0,1\}^2\subset\mathbb Z^2$, and let $Y\subseteq\Omega^B$. Write

$$X_Y=\left\{x\in\Omega^{\mathbb Z^2}: x|_{v+B},\text{ translated back to }B,\text{ lies in }Y\text{ for every }v\in\mathbb Z^2\right\}.$$

Then $X_Y$ is nonempty if and only if there is a translation-invariant probability measure $\mu$ on $\Omega^{\mathbb Z^2}$ whose marginal $\mu_B$ on $\Omega^B$ satisfies

$$\operatorname{supp}(\mu_B)\subseteq Y.$$

For the forward direction, $X_Y$ is a nonempty finite-type subshift and therefore carries a translation-invariant probability measure; its $B$-marginal is supported on $Y$. Conversely, if the displayed marginal support condition holds, translation invariance makes every translated $2\times2$ block lie in $Y$ almost surely. The intersection of these probability-one events over the countable set $\mathbb Z^2$ has probability one and is contained in $X_Y$.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [A nonempty finite-type subshift carries a stationary measure](nonempty-finite-type-subshift-carries-a-stationary-measure.md)

## Sources

- M. Pivato, *Building a stationary stochastic process from a finite-dimensional marginal*, Canadian Journal of Mathematics 53 (2001), 382–413, [doi:10.4153/CJM-2001-016-3](https://doi.org/10.4153/CJM-2001-016-3), Section 2.1, Theorem 1, p. 387 (p. 8 of [arXiv:math/0108081v1](https://arxiv.org/abs/math/0108081v1)). The theorem is stated for any finite window $U\subset\mathbb Z^D$ and specializes to $B\subset\mathbb Z^2$ here.
