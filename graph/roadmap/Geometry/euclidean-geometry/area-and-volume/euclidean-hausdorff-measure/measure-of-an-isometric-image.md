# An isometry preserves the measure of every image

Let $X$ and $Y$ be extended metric spaces with their Borel $\sigma$-algebras, and let $f:X\to Y$ preserve distances. Write $\mu_X^d$ and $\mu_Y^d$ for their $d$-dimensional Euclidean Hausdorff measures. For every integer $d\ge 0$ and every subset $A\subseteq X$,

$$
\mu_Y^d(f(A))=\mu_X^d(A).
$$

Neither surjectivity of $f$ nor measurability of $A$ is assumed.

Source: Mathlib, [Isometry.euclideanHausdorffMeasure_image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Measure.lean#L131 "Isometry.euclideanHausdorffMeasure_image").
