# Uniform strong law for dominated continuous criteria

Let $K$ be a nonempty compact metric space. On a probability space let $Y_1,Y_2,\ldots$ be pairwise independent random elements of a measurable space $\mathcal Y$ with common law $P$. Let $g:K\times\mathcal Y\to\mathbb R$ satisfy:

- $g(t,\cdot)$ is measurable for each $t\in K$;
- $g(\cdot,y)$ is continuous for each $y\in\mathcal Y$;
- for some nonnegative $P$-integrable $M$, for $P$-almost every $y$ one has $|g(t,y)|\le M(y)$ for all $t\in K$.

Then the sample means converge to their expectations uniformly on $K$ almost surely:

$$\sup_{t\in K}\left|\frac1n\sum_{i=1}^n g(t,Y_i)-\mathbb E[g(t,Y_1)]\right|\longrightarrow 0\quad\text{almost surely as }n\to\infty.$$

## Depends on

- [Metric space](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Uniform law of large numbers on a parameter set](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/uniform-llnon.md)

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Uniform continuity on a compact space](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Measurability of countable suprema](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Change of variables for expectations](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Strong law for averages of a function of the observations](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/wald-envelope/ae-tendsto-avg.md)

## Expansion

The remaining ingredients to isolate are the measurable oscillation of a random continuous function at a given scale and the uniform error bound for a finite net. The envelope need only be integrable; no common Lipschitz constant or finite-rank representation is assumed.

## Sources

- ATLAS, `MathlibExt.Probability.Statistics.MLEConsistency.UniformLLNOn` in `library/MathlibExt/Probability/Statistics/MLEConsistency.lean`, lines 141–144, for the convention for almost sure uniform convergence. The uniform strong law under the hypotheses above is derived here.
