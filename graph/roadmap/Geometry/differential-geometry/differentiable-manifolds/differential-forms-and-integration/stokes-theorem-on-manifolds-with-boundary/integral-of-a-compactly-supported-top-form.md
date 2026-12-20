# Integral of a compactly supported top form

On an oriented Hausdorff, second-countable smooth real $n$-manifold $M$, possibly with smooth boundary, integration is the unique linear functional on continuous, compactly supported real $n$-forms with the following coordinate rule. Suppose $n\geq1$ and the support is contained in the image of a connected smooth local parametrisation $p:V\to M$, with $V$ open in $\mathbb R^n$ or relatively open in a closed half-space. If $p^*\alpha=a(u)\,du_1\wedge\cdots\wedge du_n$, then

$$\int_M\alpha=\varepsilon_p\int_V a(u)\,du,$$

where $du$ is Lebesgue measure and $\varepsilon_p$ is $+1$ or $-1$ according as the coordinate frame induces or reverses the given orientation. For dimension zero the functional is the sum of the values at the finitely many points of the support, each weighted by its orientation sign.

## Construction

Take a locally finite smooth partition of unity subordinate to connected chart images. Apply the coordinate rule separately to $\rho_i\alpha$ and add: only finitely many terms meet the compact support. To compare two choices, refine them using the products of their partition functions. For a piece supported in an overlap, the coefficient of a pulled-back top form acquires the **signed** Jacobian determinant; the ordinary change-of-variables formula uses its absolute value. The chart orientation signs account for the difference. Boundary hyperplanes have zero $n$-dimensional Lebesgue measure, so the interior change of variables suffices also in boundary charts. The two sums of refined pieces are equal, proving independence. Conversely, linearity and the same finite partition force the value of any functional satisfying the coordinate rule. Reversing the orientation reverses the resulting integral.

## Depends on

- [Real differential forms up to a smooth boundary](real-differential-forms-up-to-a-smooth-boundary.md)
- [The signed real Lebesgue integral and its restriction to a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [A measurable graph is a Lebesgue null set](../../../../../MeasureTheory/lebesgue-measure/null-sets/graphs-of-measurable-functions/measurable-set-and-volume-eq-zero-graph.md): apply this to the zero function on $\mathbb R^{n-1}$ to discard the coordinate boundary.
- [Additivity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): each chart coefficient in the finite sum is continuous and compactly supported, hence integrable.
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): real scalars can be taken outside each chart integral.

## Sources

- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.2, the local integral and construction with partitions of unity.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 4, §§2–3, the change-of-variables rule and integration on manifolds.
- [Tau Ceti differential-geometry roadmap, §5.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1695-L1734), for the chart integral of a top form and orientation signs.
