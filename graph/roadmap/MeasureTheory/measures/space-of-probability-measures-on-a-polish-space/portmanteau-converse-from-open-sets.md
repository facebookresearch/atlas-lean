# Portmanteau: weak convergence from lower bounds on open sets

Let $\Omega$ be a topological space with a σ-algebra containing the open sets, let $\mu$ and $\mu_i$ be probability measures on $\Omega$, indexed along a countably generated filter $L$, and suppose that

$$\mu(G) \le \liminf_{L} \mu_i(G)$$

for every open $G \subseteq \Omega$. Then $\mu_i$ converges weakly to $\mu$ along $L$: $\int f \, d\mu_i \to \int f \, d\mu$ for every bounded continuous real $f$ (Mathlib's topology on probability measures, by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`).

## Sources

- Mathlib, `MeasureTheory.tendsto_of_forall_isOpen_le_liminf`, in `Mathlib.MeasureTheory.Measure.Portmanteau`.
- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978: Section 7.4, Proposition 7.21, implication (e) ⇒ (a).
