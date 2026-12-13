# The left-curtain coupling from a continuous law lives on two graphs

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, and let $\mu$ have no atoms. Then there are a Borel set $S \subseteq \mathbb R$ and Borel functions $T_1, T_2 : S \to \mathbb R$ such that:

1. the [left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md) $\pi_{lc}$ is concentrated on $\operatorname{graph}(T_1) \cup \operatorname{graph}(T_2)$;
2. $T_1(x) \le x \le T_2(x)$ for all $x \in S$;
3. for $x < x'$ in $S$, $T_2(x) < T_2(x')$ and $T_1(x') \notin\, ]T_1(x), T_2(x)[$.

## Depends on

- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)

## Proof depends on

- [The left-curtain transport plan is left-monotone](../left-curtain-martingale-coupling/left-curtain-transport-plan-is-left-monotone.md)
- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)
- [Borel sets with fibers of at most two points are two graphs](borel-sets-with-two-point-fibers-are-two-graphs.md)

## Proof route

For part 1, the proof uses that a monotonicity set $\Gamma$ of $\pi_{lc}$ may be reduced by any $\mu$-null set of first coordinates, in particular by countable sets; the set of $x$ with $|\Gamma_x| \ge 3$ is countable, since otherwise the accumulation lemma would give three points $y^- < y < y^+$ of some $\Gamma_x$ approximated from the right by points of $\Gamma$, a forbidden configuration; and the two-graph lemma then gives $T_1 \le T_2$. Part 2 follows for $\mu$-almost every $x$ from the martingale property after discarding a null set. In part 3, the non-crossing condition follows from left-monotonicity. A proof must give parts 2 and 3 in full, including the strict increase of $T_2$ or the reduction of $S$ that gives it.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Corollary 1.6 (stated in Section 1.3) and its proof in Section 5.1.
