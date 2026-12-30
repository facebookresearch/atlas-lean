# Feller processes solve the martingale problem of their generator

Let $E$ be a compact metric space and $(T_t)_{t\ge0}$ a Feller semigroup on $C(E)$, that is, a strongly continuous semigroup of positive contractions with $T_t1=1$, with generator $A$ and domain $\mathcal D(A)$. Let $X$ be a process with càdlàg paths in $E$, adapted to a filtration $(\mathcal F_t)$, which is Markov with semigroup $(T_t)$ in the conditional-expectation form

$$\mathbb E\bigl[f(X_{t+s})\bigm|\mathcal F_t\bigr]=T_sf(X_t)\qquad\text{a.s., for all }f\in C(E),\ s,t\ge0 .$$

Then for every $f\in\mathcal D(A)$

$$f(X_t)-f(X_0)-\int_0^tAf(X_s)\,ds$$

is an $(\mathcal F_t)$-martingale, so $X$ solves the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) with $\mu$ the law of $X_0$. Continuous paths are a special case; the paths need not be continuous.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Filtrations and adapted processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Càdlàg paths on bounded intervals](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Pushforward measure](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)

## Proof depends on

- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Pasting measurable maps](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Progressive processes are jointly measurable](../../stochastic-calculus/it-integral/measurable-to-nnreal.md)
- [Adaptedness of the time integral of a progressive process](../../stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)
- [Integrability of constants for finite measures](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integrability by a uniform norm comparison](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integrals of conditional expectations over conditioning events](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Expansion

A full proof page must establish:

- The semigroup identity $T_sf-f=\int_0^sT_uAf\,du$ in $C(E)$ for $f\in\mathcal D(A)$.
- For $t,s\ge0$: $\mathbb E[f(X_{t+s})-f(X_t)\mid\mathcal F_t]=T_sf(X_t)-f(X_t)=\int_0^sT_uAf(X_t)\,du=\mathbb E\bigl[\int_t^{t+s}Af(X_u)\,du\bigm|\mathcal F_t\bigr]$, the last step by Fubini and the Markov property, using joint measurability of $(u,\omega)\mapsto Af(X_u(\omega))$ from càdlàg paths.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (Markov processes and martingale problems).
