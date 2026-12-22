# Lebesgue measure of a full-dimensional simplex

Let $V$ be a real inner product space of finite dimension $n\ge 0$, with its Borel $\sigma$-algebra and Lebesgue volume measure $\lambda_V$. For an $n$-simplex $S$ on affinely independent vertices in $V$, let $K$ be their convex hull. Its recursive simplex volume satisfies

$$
\operatorname{vol}(S)=\operatorname{toReal}\bigl(\lambda_V(K)\bigr).
$$

Here $\operatorname{toReal}$ sends finite values to their real values and infinity to zero. The dimension of the simplex is required to equal that of $V$, including when both are zero.

Source: Mathlib, [Affine.Simplex.volume_eq_volume_real_closedInterior](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/MeasureSimplex.lean#L128 "Affine.Simplex.volume_eq_volume_real_closedInterior").
