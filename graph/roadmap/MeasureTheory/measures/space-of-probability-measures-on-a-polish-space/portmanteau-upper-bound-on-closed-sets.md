# Portmanteau: upper bound on closed sets

Let $\Omega$ be a topological space with a σ-algebra containing the open sets, such that every closed set $F$ is the pointwise limit of a sequence of bounded continuous functions $f_n : \Omega \to [0, 1]$ with $f_n = 1$ on $F$. Let $(\mu_i)$ be probability measures on $\Omega$ converging weakly to a probability measure $\mu$ along a filter $L$, that is, $\int f \, d\mu_i \to \int f \, d\mu$ along $L$ for every bounded continuous real $f$ (Mathlib's topology on probability measures, by `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`). Then for every closed $F \subseteq \Omega$,

$$\limsup_{L} \mu_i(F) \le \mu(F).$$

## Sources

- Mathlib, `MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`, in `Mathlib.MeasureTheory.Measure.Portmanteau`.
- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978: Section 7.4, Proposition 7.21(d).
