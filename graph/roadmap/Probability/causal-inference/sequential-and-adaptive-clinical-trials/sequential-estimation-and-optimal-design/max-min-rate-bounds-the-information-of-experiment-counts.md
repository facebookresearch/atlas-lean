# The max–min rate bounds the information of experiment counts

In the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md), assume pairwise separation: $\max_eD_{ij}(e)>0$ for each $i\ne j$. Fix $i$ and put $g(q)=\min_{j\ne i}\sum_eq(e)D_{ij}(e)$ for $q$ in the simplex $\Delta(\mathcal E)$. Then $g$ attains its maximum, the [max–min information rate](max-min-experiment-selection.md) $I_i$, and $I_i>0$. Moreover, for all nonnegative reals $n_e$ ($e\in\mathcal E$) with $n=\sum_en_e$,

$$
\min_{j\ne i}\sum_{e\in\mathcal E}n_eD_{ij}(e)\le I_i\,n .
$$

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)

## Proof depends on

- [Is Compact simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md): the simplex is compact.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): a continuous function on a nonempty compact set attains its maximum.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): applied to $t\mapsto e^{-t}$, it gives $D_{ij}(e)\ge0$.
- [Convexity of the real exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/convex-on-exp.md): $t\mapsto e^{-t}$ is convex.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): the square-integrable log ratio is integrable under a probability law.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): $\int(p_j/p_i)\,dP_i^e=\int_{\{p_i>0\}}p_j\,d\mu_e$.
- The minimum of finitely many continuous functions is continuous, and linear functions on $\mathbb R^{\mathcal E}$ are continuous (plain text).
- $e^x\le1$ exactly when $x\le0$ (Mathlib, `Real.exp_le_one_iff`), turning $e^{-D_{ij}(e)}\le1$ into $D_{ij}(e)\ge0$.

## Expansion

- Formalize the bound of the information of experiment counts by the max–min rate.

## Sources

- The result is derived here.
