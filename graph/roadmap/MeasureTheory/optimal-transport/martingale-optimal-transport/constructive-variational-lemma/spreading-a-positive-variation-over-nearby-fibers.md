# Spreading a positive variation over nearby fibers

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, $c$ a continuous cost satisfying the sufficient integrability condition, $\pi$ an optimal martingale transport plan of finite cost with a disintegration $(\pi_x)$, $S$ a set of [regular points](regular-points-of-a-disintegration.md) and $\Gamma = \{(x, y) : x \in S,\ y \in \operatorname{spt}(\pi_x)\}$. Let $\sigma$ be a finitely supported positive [variation](variations-of-martingale-transport-plans.md) with $\operatorname{spt}(\sigma^+) \subseteq \Gamma$ and first-coordinate support $\{x_1, \dots, x_n\}$, and let $\varepsilon > 0$. Then there are sets $A_i \subseteq [x_i - \varepsilon, x_i + \varepsilon]$ with $\mu(A_i) > 0$ such that for every $(t_1, \dots, t_n) \in A_1 \times \dots \times A_n$ there is a positive variation $\sigma_{t_1, \dots, t_n}$, close to a positive multiple of $\sigma$ in the sense of the lemma on [nearby positive variations](positive-variations-near-a-finitely-supported-variation.md), whose total variation has first-coordinate support $\{t_1, \dots, t_n\}$ and with

$$\sigma_{t_1, \dots, t_n}^+ \le \sum_{i=1}^n \mu(A_i)\, \delta_{t_i} \otimes \pi_{t_i}.$$

## Depends on

- [Regular points of a disintegration](regular-points-of-a-disintegration.md)
- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof depends on

- [Points of a regular fiber are seen by nearby fibers](points-of-a-regular-fiber-are-seen-by-nearby-fibers.md)
- [Moving support points of a positive variation](moving-support-points-of-a-positive-variation.md)
- [Positive variations near a finitely supported positive variation](positive-variations-near-a-finitely-supported-variation.md)

## Proof route

The proof translates $\sigma$ horizontally from $x_i$ to $t_i$, moves the points of $\sigma^+$ vertically to the conditional means $\tilde y$ of $\pi_{t_i}$ on small rational intervals $B_k$ with the lemma on moving support points, replaces each point mass of the positive part by the normalized restriction of $\pi_{t_i}$ to $B_k$, and scales by a small $w > 0$. A proof must establish that the measure after the replacement is an element of $V$, and that the closeness estimates are uniform in $(t_1, \dots, t_n)$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, Proposition B.6, and its proof in Appendix B.3.
