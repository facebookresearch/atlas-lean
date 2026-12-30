# Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems

Let $E$ be a metric space and $A$ a set of pairs $(f,g)$ of bounded measurable functions on $E$, and fix a path class (càdlàg or continuous). Suppose that for every probability measure $\nu$ on $E$, any two solutions of the $(A,\nu)$ [martingale problem](martingale-problems-generic-definition.md) in this path class have the same one-time marginals: $X_t$ and $X'_t$ have the same law for every $t\ge0$. Then, for every $\nu$, any two solutions of the $(A,\nu)$ martingale problem have the same finite-dimensional distributions.

Here $E$ carries its Borel σ-algebra and $f,g$ are real-valued. For every integer $r\ge 1$ and $0\le t_1<\cdots<t_r$, the vectors $(X_{t_1},\ldots,X_{t_r})$ and $(X'_{t_1},\ldots,X'_{t_r})$ have the same law on $E^r$ with the product of the Borel σ-algebras. For all bounded measurable $h_i:E\to[0,\infty)$, the expectations on the respective probability spaces satisfy

$$
\mathbb E\left[\prod_{i=1}^r h_i(X_{t_i})\right]
=\mathbb E'\left[\prod_{i=1}^r h_i(X'_{t_i})\right].
$$

**Tilting at a fixed time.** Without any uniqueness assumption, let $X$ solve the $(A,\nu)$ martingale problem in the chosen path class on $(\Omega,\mathcal F,\mathbb P)$ with filtration $(\mathcal F_t)$. For $s\ge0$ and a bounded nonnegative $\mathcal F_s$-measurable random variable $Z$ with $\mathbb E_{\mathbb P}Z>0$, put $d\mathbb Q=(Z/\mathbb E_{\mathbb P}Z)\,d\mathbb P$. Under $\mathbb Q$, the process $(X_{s+t})_{t\ge0}$ belongs to the same path class and solves the $(A,\mathbb Q\circ X_s^{-1})$ martingale problem with filtration $(\mathcal F_{s+t})_{t\ge0}$. For every $(f,g)\in A$, $0\le u\le v$ and bounded $\mathcal F_{s+u}$-measurable real random variable $H$,

$$
\mathbb E_{\mathbb Q}\left[H\left(f(X_{s+v})-f(X_{s+u})-\int_u^v g(X_{s+t})\,dt\right)\right]=0.
$$

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Filtrations and adapted processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Equality in distribution on possibly different probability spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)

## Proof depends on

- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Taking a measurable factor out of a conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Integrals of conditional expectations over conditioning events](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Integration against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Real and nonnegative integrals of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Integral of an indicator](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (from one-dimensional to finite-dimensional uniqueness).
- Mathlib, [translation of interval integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L968-L970) and [additivity on adjacent intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1099-L1102).
- Mathlib, [measurable functions of identically distributed variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L106-L108) and [equality of their integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L182-L183).
- Mathlib, [the π-system of measurable boxes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Pi.lean#L45-L47) and [generation of the finite product σ-algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Pi.lean#L107-L111).
