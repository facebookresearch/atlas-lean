# A common finite-volume support for Gaussian projections of the unit ball

Let $E$ be a finite-dimensional real inner-product space of dimension $d$, with its Borel sigma-algebra. Let $m$ be a natural number with $m\le d$. With $\gamma_m$ the law of $m$ independent standard Gaussian rows in $E$ and $\nu=\gamma_m\otimes\operatorname{vol}_m$, there is a Borel set $D\subseteq E^m\times\mathbb R^m$ such that

$$
(A,As)\in D\quad\text{for every $A$ and every $\|s\|\le1$},
\qquad \nu(D)\le192^d.
$$

Write $(As)_i=\langle A_i,s\rangle$. The set is shared by all signals in the unit ball; its bound is on joint reference mass, not on volume for each array. The case $m=0$ uses an empty array and the label space $\mathbb R^0$ with its one-point volume measure, and includes the case $d=0$.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Finite dimensionality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Expansion

State the operator-norm estimate from a half-unit net, and the measurability and joint Gaussian-row times label-volume bound for the resulting common support. Include the bound by the number of net points times $32^m$, with the empty row family allowed. These are `opNorm_le_twice_net`, `measurableSet_netProjectionSupport`, and `netProjectionSupport_volume` in `GaussianRegression/Support.lean`, lines 232–286 and 296–326. A volumetric net alone does not give the joint mass bound.

## Sources

- [Measurable finite-net support and its volume bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Support.lean#L232-L269)
- [Operator-norm net bound and `exists_projection_support`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Support.lean#L270-L326)
