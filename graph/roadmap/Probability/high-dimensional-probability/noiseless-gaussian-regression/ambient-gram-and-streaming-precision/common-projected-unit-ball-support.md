# A common finite-volume support for Gaussian projections of the unit ball

Let $d\ge1$ and $1\le m\le d$ be integers. With $\gamma_m$ the law of $m$ independent standard Gaussian rows in $\mathbb R^d$ and $\nu=\gamma_m\otimes\operatorname{vol}_m$, there is a Borel set $D$ of row–label pairs such that

$$
(A,As)\in D\quad\text{for every $A$ and every $\|s\|\le1$},
\qquad \nu(D)\le192^d.
$$

The set is shared by all signals in the unit ball. The upper bound is on joint reference mass; no per-array volume upper bound is asserted.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Sources

- [Measurable finite-net support and its volume bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Support.lean#L232-L269)
- [Operator-norm net bound and `exists_projection_support`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Support.lean#L270-L326)
