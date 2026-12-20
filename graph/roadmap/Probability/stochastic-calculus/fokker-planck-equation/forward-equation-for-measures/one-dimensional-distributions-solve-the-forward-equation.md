# One-dimensional distributions of a martingale-problem solution solve the forward equation

Let $E$ be a metric space that is complete and [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md), with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), let $A$ be a map from a subset $\mathcal D(A)$ of the bounded real-valued Borel functions on $E$ to the bounded real-valued Borel functions on $E$, and let $\mu$ be a Borel [probability measure](../../../foundations/probability-measures/is-probability-measure.md) on $E$. Let $X = (X_t)_{t \ge 0}$ be an $E$-valued process on a probability space $(\Omega, \mathcal F, \mathbb P)$ that [solves the $(A, \mu)$ martingale problem](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md) with respect to a filtration $(\mathcal F_t)_{t \ge 0}$: $X_0$ has law $\mu$, and

$$f(X_t) - f(X_0) - \int_0^t Af(X_s) \, ds$$

is an $(\mathcal F_t)$-martingale for every $f \in \mathcal D(A)$, the time integral being taken with respect to [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md). The page assumes that $\mathcal D(A)$ is a linear subspace, that $A$ is linear, and that $X$ is $(\mathcal F_t)$-adapted with continuous or càdlàg paths, as the linked definition of a solution requires. Then the family of one-dimensional distributions $\nu_t = \mathbb P \circ X_t^{-1}$, $t \ge 0$, are a [solution of the forward equation for](forward-equation-of-an-operator.md) $(A, \mu)$: for every $t \ge 0$ and every $f \in \mathcal D(A)$,

$$\int_E f \, d\nu_t = \int_E f \, d\mu + \int_0^t \int_E Af \, d\nu_s \, ds.$$

## Depends on

- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Solution of the forward equation for an operator](forward-equation-of-an-operator.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Set integrals of a martingale agree at comparable times](../../../martingales/martingales-submartingales-and-supermartingales/martingale-set-integral-eq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

The source prints no proof. No page states the joint measurability of $(s, \omega) \mapsto Af(X_s(\omega))$ on $[0, t] \times \Omega$ for an adapted process $X$ with continuous or càdlàg paths, which the integrability hypothesis of [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) needs for the exchange of $\mathbb E$ and $\int_0^t ds$. Leads: [Progressive processes are jointly measurable](../../it-integral/measurable-to-nnreal.md), and Mathlib's `MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous` (`Mathlib/Probability/Process/Adapted.lean`), which makes a continuous strongly adapted process strongly progressive. A good expansion gives that step a page from a source that proves it, for càdlàg paths as well.

## Sources

- T. G. Kurtz, "Martingale problems for conditional distributions of Markov processes", *Electronic Journal of Probability* 3 (1998), paper no. 9, 1–29, <https://doi.org/10.1214/EJP.v3-31>, read in the journal's copy: Section 1, p. 2.
