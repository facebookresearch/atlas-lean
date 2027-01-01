# Convergence in distribution

Let $\mathcal F$ be a filter on an index set $I$, and let $E$ be a topological space with a σ-algebra containing
all open sets. Let $(\Omega_i, P_i)$ for $i \in I$ and $(\Omega, P)$ be probability spaces, not necessarily distinct.
Consider maps $X_i : \Omega_i \to E$ and $Z : \Omega \to E$.

The family $(X_i)_{i \in I}$ *converges in distribution* to $Z$ along $\mathcal F$ when both conditions hold:

- Each $X_i$ agrees $P_i$-almost everywhere with a measurable map, and $Z$ agrees $P$-almost everywhere with a
  measurable map.
- The laws $\nu_i$ of $X_i$ under $P_i$ converge weakly along $\mathcal F$ to the law $\nu$ of $Z$ under $P$.
  This means that for every bounded continuous $f : E \to \mathbb R$,

    $$\int_E f\,d\nu_i \longrightarrow \int_E f\,d\nu \quad \text{along } \mathcal F.$$

The improper filter, which contains the empty set, is allowed.

## Sources

- [Mathlib, `MeasureTheory.TendstoInDistribution`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L50-L69).
- [Mathlib, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean#L363-L372) (meaning of weak convergence).
