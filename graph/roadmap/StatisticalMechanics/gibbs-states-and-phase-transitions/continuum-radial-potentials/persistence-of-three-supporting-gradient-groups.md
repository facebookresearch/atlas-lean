# Three separated supporting-gradient groups persist under a small attraction

Let $W$ be a compact subset of $(0,\infty)\times\mathbb R$, let $P$ be a finite convex pressure, and let $\lambda_0\in\operatorname{int}W$. Suppose

$$\partial P(\lambda_0)=\operatorname{conv}(K_1\cup K_2\cup K_3),\qquad B(g,\gamma)\subseteq\partial P(\lambda_0),$$

where $\gamma>0$ and the $K_i$ are nonempty compact convex sets whose density-coordinate projections are nonnegative and strictly ordered. Fix $\zeta>0$ so that the projections of the enlarged sets $K_i+B(0,\zeta)$ remain disjoint and $g$ lies in the convex hull of no two of them.

There are constants $S<\infty$ and $a_*>0$ such that, whenever $0<a<a_*$ and a physical pressure $Q$ satisfies $\|Q-P\|_W\le a^2$, the quadratic transform $T_aQ$ has a point $\lambda'\in\operatorname{int}W$ with

$$|\lambda'-\lambda_0|\le Sa,
\qquad
g\in\partial(T_aQ)(\lambda')=
\operatorname{conv}(J_1\cup J_2\cup J_3).$$

Here every $J_i$ is nonempty, compact, and convex, has nonnegative density projection, and lies in $K_i+B(0,\zeta)$. Thus an approximation accurate to order $a^2$, followed by an attractive perturbation of mass $a$, preserves the three separated supporting-gradient groups.

## Depends on

- [The ideal pressure has three separated groups of supporting slopes](initial-triple-of-supporting-slopes.md)
- [Physical Kac attractions converge to the quadratic pressure transform](physical-kac-approximation.md)

## Sources

- Formal development at openai/math commit `3344da59`: [`three_group_persistence`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/Persistence.lean#L11-L68).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 5, Lemma 5.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
