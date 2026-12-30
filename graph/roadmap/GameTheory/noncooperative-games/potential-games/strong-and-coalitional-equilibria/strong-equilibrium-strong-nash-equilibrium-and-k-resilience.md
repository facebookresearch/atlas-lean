# Strong equilibrium

Let each player $i$ in a set $I$ have a strategy set $S_i$ and a cost function $c_i : \prod_{j\in I} S_j \to \mathbb{R}$. A pure profile $s \in \prod_{j\in I} S_j$ is a *strong equilibrium* if no nonempty coalition $C \subseteq I$ can switch to a profile $t$ with

$$
t_j = s_j \quad (j \notin C), \qquad c_i(t) < c_i(s) \quad (i \in C).
$$

The coalition may be infinite. If there are no players, the condition holds vacuously.

## Related results

Every [strong Nash equilibrium](strong-nash-equilibrium.md) [is a strong equilibrium](../is-strong-equilibrium-2.md). In turn, a strong equilibrium satisfies [$k$-resilience](k-resilience.md) [for every nonnegative integer $k$](../is-kresilient-2.md).

With decidable equality on players, both [strong equilibrium](../is-pure-nash-3.md) and [strong Nash equilibrium](../is-pure-nash-2-2.md) imply [pure Nash equilibrium](../is-pure-nash.md), which is [equivalent to $1$-resilience](../is-kresilient-one-iff-is-pure-nash.md).

## Sources

- Amir Epstein, Michal Feldman and Yishay Mansour, [*Strong Equilibrium in Cost Sharing Connection Games*](https://doi.org/10.1016/j.geb.2008.07.002), Games and Economic Behavior 67 (2009), §2.1, p. 54 (not read; unverified).
