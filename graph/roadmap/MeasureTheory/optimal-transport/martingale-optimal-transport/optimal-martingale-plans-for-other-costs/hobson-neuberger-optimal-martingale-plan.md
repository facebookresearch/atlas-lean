# The Hobson–Neuberger optimal martingale plan

Let $\mu \preceq_C \nu$ be probability measures with finite first moment and let $\mu$ have no atoms. For the cost $c(x, y) = -|y - x|$ there is exactly one optimal martingale transport plan $\pi_{HN}$, and there are nondecreasing functions $T_1 \le T_2$ with $T_1(x) \le x \le T_2(x)$ such that $\pi_{HN}$ is concentrated on the union of their graphs.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Existence of optimal martingale transport plans](../left-curtain-martingale-coupling/existence-of-optimal-martingale-transport-plans.md)
- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)
- [Comparison of rerouted absolute-value costs](comparison-of-rerouted-absolute-value-costs.md)
- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)
- [Borel sets with fibers of at most two points are two graphs](../uniqueness-and-structure-of-the-left-curtain-coupling/borel-sets-with-two-point-fibers-are-two-graphs.md)
- [Convex sets of martingale plans on two-point fibers are singletons](../uniqueness-and-structure-of-the-left-curtain-coupling/martingale-plans-on-two-point-fibers.md)

## Proof

Since $c(x, y) = -|y - x| \ge -(|x| + |y|)$ is continuous, an optimal plan exists by the existence theorem, and its cost is finite. Let $\pi$ be optimal and $\Gamma$ a set given by the variational lemma. For $(x, y^\pm), (x', y') \in \Gamma$ with $y^- < y' < y^+$, take $\lambda$ with $y' = \lambda y^+ + (1 - \lambda) y^-$ and the measures

$$\alpha = \lambda \delta_{(x, y^+)} + (1 - \lambda) \delta_{(x, y^-)} + \delta_{(x', y')}$$

 and its competitor

$$\alpha' = \lambda \delta_{(x', y^+)} + (1 - \lambda) \delta_{(x', y^-)} + \delta_{(x, y')}.$$

Then $\int c\,d\alpha - \int c\,d\alpha' = B - A$ in the notation of the comparison lemma, so $\alpha'$ is strictly cheaper whenever $A < B$. Discarding the $\mu$-null set of $x$ where $\pi_x$ fails to have barycenter $x$ or to live on $\Gamma_x$, we may assume $\Gamma_x \subseteq \{x\}$ or $\inf \Gamma_x < x < \sup \Gamma_x$ for all $x$; then for the triples above with $x \in\, ]y^-, y^+[$ the comparison lemma forbids

$$y' \le x' < x \quad \text{and} \quad x < x' \le y'. \tag{23}$$

*At most two points per fiber.* Suppose the set $A$ of $a$ with $|\Gamma_a| \ge 3$ is uncountable. For $a \in A$ choose three points $S_a \subseteq \Gamma_a$ with one on each side of $a$, possible since $\inf \Gamma_a < a < \sup \Gamma_a$, and apply the accumulation lemma to $\{(a, y) : a \in A, y \in S_a\} \subseteq \Gamma$. It gives $a$ and $b_1 < b_2 < b_3$ in $S_a$, so $b_1 < a < b_3$, approximated from both sides by points of $\Gamma$. If $b_2 \le a$, pick $a_0 > a$ close to $a$ with $b_0^- , b_0^+ \in \Gamma_{a_0}$ close to $b_1, b_3$, so that $b_0^- < b_2 < b_0^+$ and $a_0 \in\, ]b_0^-, b_0^+[$; the triple $(a_0, b_0^\pm), (a, b_2)$ has $y' = b_2 \le x' = a < x = a_0$, which (23) forbids. If $b_2 > a$, use $a_0 < a$; then $x = a_0 < x' = a < y' = b_2$, also forbidden. So $A$ is countable and, $\mu$ having no atoms, $\mu$-null; discarding it, $|\Gamma_x| \le 2$ for all $x$.

*Two monotone graphs.* By the two-graph lemma, $\Gamma$ is the union of the graphs of Borel functions $T_1 \le T_2$ on its projection, and after the reduction above $T_1(x) \le x \le T_2(x)$. If $x < x'$ and $T_2(x) > T_2(x')$, the triple $(x, T_1(x)), (x, T_2(x)), (x', T_2(x'))$ has $T_1(x) \le x < x' \le T_2(x') < T_2(x)$, so $y' = T_2(x')$ lies strictly between $y^\pm$ and $x < x' \le y'$, which (23) forbids; so $T_2$ is nondecreasing, and symmetrically $T_1$.

*Uniqueness.* The set of optimal plans is convex, and by the above each optimal plan is concentrated on a Borel set with fibers of at most two points; the lemma on two-point fibers shows that it has one element.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.4, Theorem 7.3 and its proof.
