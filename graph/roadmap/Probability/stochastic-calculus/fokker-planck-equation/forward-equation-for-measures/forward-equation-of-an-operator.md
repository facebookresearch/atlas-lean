# Solution of the forward equation for an operator

Let $E$ be a metric space that is complete and [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md), with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), let $B(E)$ be the set of bounded Borel measurable functions $f \colon E \to \mathbb{R}$, and let $\mathcal P(E)$ be the set of Borel [probability measures](../../../foundations/probability-measures/is-probability-measure.md) on $E$. For $\mu \in \mathcal P(E)$ and $f \in B(E)$ write $\mu f = \int_E f \, d\mu$. Let $A$ be a map from a subset $\mathcal D(A)$ of $B(E)$ to $B(E)$, not necessarily linear.

A function $t \mapsto \nu_t$ from $[0, \infty)$ to $\mathcal P(E)$ such that $t \mapsto \nu_t(\Gamma)$ is Borel measurable for every Borel set $\Gamma \subseteq E$ is called a *solution of the forward equation for* $(A, \nu_0)$ when

$$\nu_t f = \nu_0 f + \int_0^t \nu_s A f \, ds$$

for every $t \ge 0$ and every $f \in \mathcal D(A)$, the integral being taken with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md).

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

None.

## Sources

- T. G. Kurtz, "Martingale problems for conditional distributions of Markov processes", *Electronic Journal of Probability* 3 (1998), paper no. 9, 1–29, <https://doi.org/10.1214/EJP.v3-31>, read in the journal's copy: Section 1, p. 2.
