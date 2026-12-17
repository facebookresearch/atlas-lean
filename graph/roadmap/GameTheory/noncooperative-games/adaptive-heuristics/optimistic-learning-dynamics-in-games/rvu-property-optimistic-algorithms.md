# Regret bounded by variation in utilities for optimistic algorithms

1. **Optimistic follow the regularized leader.** Let $K$ be a set in a real normed space, let $R$ be a regularizer that is $1$-strongly convex on $K$ (with respect to the norm of the space) and such that $c + R$ attains its minimum on $K$ for every continuous linear functional $c$, let $\eta > 0$, let $\ell_0, \ell_1, \dots$ be continuous linear losses, and let $x$ be a [run of optimistic follow the regularized leader](../../../../ComputerScience/machine-learning/online-learning-and-boosting/follow-the-leader-and-fictitious-play/is-optimistic-ftrlrun.md) with the previous loss as its prediction ($x_0$ minimizes $R$ on $K$). Then for every $u \in K$ and every $T$,

    $$\sum_{t=1}^{T} \ell_t(x_t - u) \le \frac{R(u) - R(x_0)}{\eta} + \eta V_T - \frac{S_T}{4\eta},$$

    where $V_T = \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert^2$, the norm of a loss being its operator norm (the dual norm), and $S_T = \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert^2$. If $R \le M$ on $K$, the same holds with $M - R(x_0)$ in place of $R(u) - R(x_0)$.
2. **Optimistic Hedge.** Let $n \ge 1$ and $\eta > 0$, let $\ell_t \in \mathbb{R}^n$ be the loss of round $t \ge 1$ and $\ell_0 \in \mathbb{R}^n$ the initial prediction, and let $x_0$ be the uniform strategy, $x_1(i) \propto x_0(i) \exp(-\eta \ell_0(i))$ and $x_{t+1}(i) \propto x_t(i) \exp\bigl(-\eta (2 \ell_t(i) - \ell_{t-1}(i))\bigr)$ for $t \ge 1$ ([exponential reweighting](../../no-regret-dynamics/exp-weight.md)). Then $x$, in $\mathbb{R}^n$ with the $\ell_1$ norm, is a run of optimistic follow the regularized leader on the [simplex](../../../../Analysis/convex-analysis-and-variations/mirror-descent/simplex.md) with the negative Shannon [entropy](../../../../Analysis/convex-analysis-and-variations/mirror-descent/entropy.md) $\sum_i x_i \log x_i$ as regularizer, with $0 \log 0 = 0$, and the linear losses $y \mapsto \langle \ell_t, y \rangle$, and for every mixed strategy $u$ and every $T$,

    $$\sum_{t=1}^{T} \langle \ell_t, x_t - u \rangle \le \frac{\log n}{\eta} + \eta \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert_\infty^2 - \frac{1}{4\eta} \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert_1^2,$$

    where $\log$ is the natural logarithm.
3. For $\eta > 0$, $\eta \le 1/(4\eta)$ if and only if $\eta \le 1/2$.
4. For $n \ge 2$ and $0 < \eta \le 1/2$, some [online learning algorithm on the simplex](../simplex-algorithm.md) starts from the uniform strategy and follows the update of item 2 against every loss sequence, and every such algorithm has [the RVU property](../has-rvuproperty.md) with $\alpha = (\log n)/\eta$, $\beta = \eta$ and $\gamma = 1/(4\eta)$.
5. **A fixed step size does not give vanishing regret.** For $\eta > 0$, two actions and the losses $\ell_0 = 0$, $\ell_t = (1, 0)$ for odd $t$ and $\ell_t = (0, 1)$ for even $t \ge 2$, every run of the update of item 2 from the uniform strategy has regret against each action $b$ at least $cT - 1$ after $T$ rounds, where $c = \bigl(1/(1 + e^{-\eta}) + 1/(1 + e^{-2\eta}) - 1\bigr)/2 > 0$.

## Related topics

- [Optimistic Hedge in a repeated normal-form game](optimistic-hedge-in-games.md): the update of item 2 specialized to $\ell_0 = 0$, run by every player of a finite normal-form game against its expected loss vectors in $[0, 1]$.

## Sources

- V. Syrgkanis, A. Agarwal, H. Luo, R. E. Schapire, "Fast Convergence of Regularized Learning in Games", NeurIPS 2015, arXiv:1507.00407v5: Definition 3 (the RVU property, there for vanishing-regret algorithms and a pair of dual norms), Proposition 7 with its proof in Appendix C (item 1 on the simplex, with $\alpha = (\sup R - \inf R)/\eta$) and Section 5 (optimistic Hedge as optimistic follow the regularized leader with the entropy). Item 1 on a set of a normed space under the hypothesis that every linear perturbation of $R$ attains its minimum, item 2's constant $\log n$, item 3, the condition $n \ge 2$ of item 4 and item 5 are derived here.
- A. Rakhlin, K. Sridharan, "Optimization, Learning, and Games with Predictable Sequences", NeurIPS 2013, arXiv:1311.1869.
