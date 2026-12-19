# Subquadratic-memory sample bound at uniform success one-half

A universal positive constant gives an angular sample lower bound of order $d\log_2(1/\varepsilon)$ already at uniform-prior success $1/2$.

Use the following stopping experiment. An independent seed with any probability law on a measurable space selects a rule of width $2^{M(d)}$. Its initial and row/label updates are PMFs on a stop bit and a state. A stop tags the state with its time and freezes it; at horizon $T$ every active state gets tag $(T,\text{state})$. Each time and state determines a probability law on unit outputs. At each active update, the fresh standard Gaussian row $x$ in $\mathbb R^d$ is paired with the exact label $\langle x,s\rangle$ of the unit signal $s$. The conditional success at $(s,\omega,x)$ is the mass of the closed angular cap of radius $\varepsilon$ after all the PMF updates and the terminal output law are composed.

The learner is admissible: for almost every seed each transition atom map is almost-everywhere measurable for the Gaussian-row times Lebesgue-label measure; at every real radius, the conditional success is almost-everywhere measurable for seed–rows at each fixed signal and for sphere–(seed–rows) jointly. The fixed-signal condition is required even though the bound below uses only the joint experiment. Write $P_{\rm av}(\varepsilon)$ for the nonnegative lower integral of conditional success under the uniform unit-sphere probability times the seed–row product.

There exists a real $c>0$ such that for every $M:\mathbb N\to\mathbb N$ with $M(d)=o(d^2)$ there is a natural $d_0$ with the following property. For every $d\ge d_0$, every natural $T$, every $0<\varepsilon\le1/10$ and every admissible learner above, if $P_{\rm av}(\varepsilon)\ge1/2$, then

$$
T\ge c\,d\log_2(1/\varepsilon).
$$

The hypothesis here is uniform-prior success. The named theorem does not state a pointwise-success alternative or a fixed-quadratic-memory version.

## Expansion

State the one-half reflection obstruction and the logarithmic extraction for the old deterministic-tape model, and isolate the seed averaging and the Borel-version and tape transfers to this PMF rule. A two-thirds statement does not give the needed one-half bound.

## Depends on

- [Finite kernel learner](../finite-kernel-learner.md)
- [Completed rules](../completed-rules.md)
- [Sphere law](../sphere-law.md)
- [Conditional success](../conditional-success.md)
- [Joint success measurability](../joint-success-measurable.md)
- [Angular error](../angular-error.md)
- [Unit Sphere](../unit-sphere.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Observation Reference](../observation-reference.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

None listed.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.half_precision`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Estimates/HalfPrecision.lean#L338-L359).
- [Exact proposition `HalfPrecision`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L210-L218); [stopping experiment and admissibility](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L25-L95).
