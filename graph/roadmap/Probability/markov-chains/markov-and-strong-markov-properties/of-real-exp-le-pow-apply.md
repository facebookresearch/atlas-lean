# Uniform returns under a drift condition

Let $\kappa$ be a Markov kernel on $S$, let
$A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative and measurable with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$. Suppose that one step from any $u \in A$ lands in $A$ with
probability at least $q$, with $0 < q \le 1$, and almost surely lands in $A$ or in a finite set
$B$ disjoint from $A$. Then for every time $n$ and every $u \in A$,

$$\exp\Bigl(-\frac{1 - q}{q} \sum_{y \in B} \frac{V(y)}{\delta}\Bigr) \le \kappa^n(u, A),$$

so the chain started in $A$ is in $A$ at every time with probability bounded below uniformly.

## Sources

- derived here. The bound is proved without a renewal theorem, from the mean entrance-time bound `sum_pow_restrict_compl_apply_univ_le` and the first-passage bound `mul_one_sub_pow_restrict_compl_le_pow_apply`.
