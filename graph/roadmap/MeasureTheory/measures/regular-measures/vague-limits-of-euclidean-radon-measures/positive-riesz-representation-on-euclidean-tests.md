# Positive Riesz representation on Euclidean tests

Write $C_c(\mathbb R^n)$ for the real continuous functions on Euclidean space whose nonzero set has compact closure. Let $L:C_c(\mathbb R^n)\to\mathbb R$ be real linear and positive, meaning $L(f)\ge0$ whenever $f(x)\ge0$ for all $x$. There is a unique positive Radon measure $\mu$ on $\mathbb R^n$ such that

$$
L(f)=\int_{\mathbb R^n} f\,d\mu\qquad\text{for every }f\in C_c(\mathbb R^n).
$$

The measure is taken on Borel sets. No global uniform-norm bound on $L$ or finiteness of $\mu(\mathbb R^n)$ is assumed.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Regular measure](../radon-measures/regular.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compact-by-compact bounds on vector tests](../radon-representation-on-vector-tests/compact-by-compact-bounds-on-vector-tests.md): with $m=1$, a positive functional is bounded on the tests supported in each compact set, by comparison with a cutoff equal to one there.
- [Radon representation with a unit vector density](../radon-representation-on-vector-tests/unit-density-representation-on-vector-tests.md): for $n\ge1$ and $m=1$ it gives $L(f)=\int f\sigma\,d\mu$ with $|\sigma|=1$ almost everywhere. Ruling out a negative sign on a set of positive measure requires testing positivity with a cutoff near a compact subset of that set.
- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md): for $K\subset U$ compact in an open set, first choose a bounded open $V$ with $K\subset V$ and $\overline V\subset U$. Separate $K$ from $V^c$ so even the closure of the nonzero set lies in $U$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.2, Theorem 5.9 and proof, pp. 129–131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=132), with the compact-support notation of [Definition 1.54, p. 26](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29).
- Mathlib, [`RealRMK.integral_rieszMeasure` and `RealRMK.regular_rieszMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean#L338-L354) for representation and regularity, and [`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean#L406-L417) for uniqueness, on locally compact Hausdorff spaces with their Borel σ-algebra.
