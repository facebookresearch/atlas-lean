# Weak type one for centered Radon maximal averages

For $n\ge1$ there is a constant $C(n)$ such that the following holds for every positive Radon measure $\mu$ on $\mathbb R^n$ and every real $f\in L^1(\mathbb R^n;\mu)$. On $S=\operatorname{supp}\mu$ let $M_\mu f$ be the supremum of the $\mu$-averages of $|f|$ over positive-radius closed balls centered at the evaluation point. For every $\lambda>0$,

$$
 \mu^*\bigl(\{x\in S:M_\mu f(x)>\lambda\}\bigr)
 \le \frac{C(n)}{\lambda}\int_{\mathbb R^n}|f|\,d\mu.
$$

Here $\mu^*$ is the outer measure induced by $\mu$ on arbitrary subsets.

One may take $C(n)$ to be the dimension-dependent multiplicity bound in the Besicovitch covering theorem.

## Depends on

- [Centered maximal function relative to a Radon measure](centered-maximal-function-relative-to-a-radon-measure.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Besicovitch covering of a bounded set of centers](../../../differentiation-of-measures/besicovitch-bounded-centers/closed-ball-coverings-of-bounded-centers.md): take $C(n)=P_n$, the multiplicity bound in the first conclusion for a cover of the centers by original balls.
- [Sum of masses of closed balls with bounded overlap](sum-of-masses-of-closed-balls-with-bounded-overlap.md): use the measure with density $|f|$ on the selected balls.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Monotonicity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Integrating against a measure with a density](../../../absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): use the measure with density $|f|$ on Borel sets, taking a measurable representative.
- [Integral of a nonnegative integrable function](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): compare its mass on each ball with the real integral in the average.
- [Locally finite measures on σ-compact pseudometrizable spaces are regular](../../../measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): the measure with density $|f|$ is finite on Euclidean space.
- [Continuity from below for increasing families of sets](../../../measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): exhaust the strict level set by bounded sets of centers, using outer measure on arbitrary subsets.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§4.5, Theorem 4.36, first estimate and proof, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114) for the strict level, the witnessing averages and the constant; [§4.1, Theorem 4.2(1) and discussion, pp. 87–88](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90) for the original closed balls and their multiplicity; [§2.2, Theorem 2.17, pp. 43–44](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=46) for the exhaustion by bounded sets of centers, not the enlargement of balls. See [Definition 4.1, p. 86](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=89) for the outer measure convention and the [proof of Lemma 4.16, p. 98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101) for the closed-ball convention. Restriction to the support ensures positive denominators.
- Mathlib, [`MeasureTheory.withDensity_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L43-L45) for the value of a measure with a nonnegative density on a measurable set.
