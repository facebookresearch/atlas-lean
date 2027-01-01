# Decomposition and dichotomy for martingale densities

Let $\mu$ be a finite measure and $\nu$ a probability measure on
$(\Omega,\mathcal F)$, with increasing sigma-fields $\mathcal F_n$
generating $\mathcal F$. Assume
$\mu|_{\mathcal F_n}\ll\nu|_{\mathcal F_n}$ and choose nonnegative
Radon--Nikodym densities $X_n$. Set $X=\limsup_nX_n$ with values in
$[0,\infty]$. Then $X_n$ is a $\nu$-martingale and converges $\nu$-almost
surely to the finite value $X$, and the measure decomposition is

$$\mu=X\nu+\mathbf1_{\{X=\infty\}}\mu.$$

Consequently

$$\mu\ll\nu\ \Longleftrightarrow\ X<\infty\ \mu\text{-a.e.}
 \ \Longleftrightarrow\ \int X\,d\nu=\mu(\Omega),$$

and

$$\mu\perp\nu\ \Longleftrightarrow\ X=\infty\ \mu\text{-a.e.}
 \ \Longleftrightarrow\ \int X\,d\nu=0.$$

The lemma permits a mixture of absolutely continuous and singular parts;
it does not assert that every such pair of measures is in one of the two
extreme cases.
In particular, if $P,Q$ are probabilities on
$\mathcal F=\sigma(\bigcup_n\mathcal F_n)$ and
$Q|_{\mathcal F_n}=W_nP|_{\mathcal F_n}$ with $\mathbb E_PW_n=1$, then
finite $Q$-almost-sure $\limsup W_n$ implies $\mathbb E_PW=1$, while
infinite $Q$-almost-sure $\limsup W_n$ implies $W=0$ $P$-almost surely.
Here $W=\lim W_n$ only $P$-almost surely; the globally defined limsup is
what is evaluated under $Q$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Restriction to a sub-σ-algebra](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-sub-algebra/a-measure-on-a-coarser-sigma-algebra.md)
- [Restriction to a set](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Filtrations and martingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Integration against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Uniqueness of conditional expectation from set integrals](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Martingale almost-sure convergence](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [The Lp martingale convergence theorem](../../martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md)
- [Dominated convergence for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Positivity of a density under reverse absolute continuity](../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-reverse-ac-iff-positive.md)
- [Change of measure by a quotient of densities](../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-div-eq-iff-ac.md)
- [Measurability of countable suprema](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Measurability of countable infima](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md)
- [Integration against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Vanishing of a nonnegative function with zero integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Strong law for indicator sums](../../laws-of-large-numbers/strong-law-of-large-numbers/pairwise-independent-events/pairwise-indep-slln.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 12.2, Lemma 12.2 and decomposition (12.4).
