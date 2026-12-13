# Convex sets of martingale plans on two-point fibers are singletons

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, and let $E$ be a nonempty convex set of martingale transport plans from $\mu$ to $\nu$ such that every $\pi \in E$ is concentrated on a Borel set $\Gamma^\pi$ with $|\Gamma^\pi_x| \le 2$ for every $x$. Then $E$ has exactly one element.

## Depends on

- [Martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/martingale-transport-plans.md)

## Proof depends on

- [Borel sets with fibers of at most two points are two graphs](borel-sets-with-two-point-fibers-are-two-graphs.md)

## Proof

Let $\pi, \pi' \in E$ and $\bar\pi = (\pi + \pi')/2 \in E$, concentrated on $\Gamma = \Gamma^{\bar\pi}$; by the two-graph lemma, $\Gamma$ is the union of the graphs of Borel functions $T_1 \le T_2$. Since $\pi, \pi' \le 2 \bar\pi$, both are concentrated on $\Gamma$, so for $\mu$-almost every $x$ their conditional laws $\pi_x$ and $\pi'_x$ are probability measures on $\{T_1(x), T_2(x)\}$ with barycenter $x$. If $T_1(x) < T_2(x)$, the barycenter fixes the weights $\frac{T_2(x) - x}{T_2(x) - T_1(x)}$ and $\frac{x - T_1(x)}{T_2(x) - T_1(x)}$; if $T_1(x) = T_2(x)$, both laws are the Dirac mass there. So $\pi_x = \pi'_x$ for $\mu$-almost every $x$, and $\pi = \pi'$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 5.1, Lemma 5.6 and its proof.
