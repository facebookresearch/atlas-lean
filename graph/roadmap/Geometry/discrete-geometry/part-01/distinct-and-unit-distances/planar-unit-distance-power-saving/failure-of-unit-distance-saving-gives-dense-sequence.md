# Failure of a strict saving gives a dense algebraic sequence

Let $u(n)$ be the maximum number of unordered unit-distance pairs in an $n$-point subset of the Euclidean plane. Suppose there are no real constants $C>0$ and $1\le\beta<4/3$ with $u(n)\le C n^\beta$ for every natural number $n$.

There are nonempty finite sets $X_i$ in the plane and real numbers $t_i\ge1$, indexed by the natural numbers, with $t_i\to\infty$ and $|X_i|=t_i^3$ for every $i$. Both coordinates of every point of every $X_i$ are algebraic over $\mathbb{Q}$. If

$$
I(X)=\#\{(p,q)\in X\times X:\operatorname{dist}(p,q)=1\},
$$

then for every real $\varepsilon>0$, eventually $|X_i|\le t_i^{3+\varepsilon}$ and $I(X_i)\ge t_i^{4-\varepsilon}$. The latter is an **ordered** count; the bound whose failure is assumed uses the unordered count.

## Depends on

- [The extremal unit-distance count is attained](extremal-unit-distance-count-is-attained.md)
- [Ordered and unordered unit-distance counts](../ordered-and-unordered-unit-distance-counts.md)

## Proof depends on

- Arbitrarily large finite counterexamples at each fixed $1\le\beta<4/3$ when the bound fails, as in `arbitrarily_large_counterexample`.
- [Algebraic configurations preserve a lower bound on unit pairs](algebraic-configurations-preserve-unit-pairs.md)

## Sources

- [Fixed Lean source](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Powers.lean#L242-L303), `OAI.PlanarUnitDistances.counterexample_power_sequence`. Its incidence count with both arguments equal to $X$ is the ordered count $I(X)$ above. The predicates `Upper` and `Lower` quantify over every positive error in the exponent, with the inequality required eventually for each error.
- [Fixed Lean source for the large-counterexample step](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Basic.lean#L85-L135), `arbitrarily_large_counterexample` and `counterexample_sequence`.
