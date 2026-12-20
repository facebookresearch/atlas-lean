# Best low-rank approximation in a Kronecker covariance norm

Let $F\in\mathbb R^{n\times r}$, and let $V_1\in\mathbb R^{n\times n}$ and $V_2\in\mathbb R^{r\times r}$ be symmetric positive definite. Write $S_a=V_a^{1/2}$ for their symmetric positive definite square roots, so $S_a$ is invertible and $S_a^2=V_a$. For every $X\in\mathbb R^{n\times r}$, with $\operatorname{vec}$ stacking columns,

$$\|X\|_V^2:=\operatorname{tr}(V_1^{-1}XV_2^{-1}X^{\mathsf T})=\operatorname{vec}(X)^{\mathsf T}(V_2\otimes V_1)^{-1}\operatorname{vec}(X)=\|S_1^{-1}XS_2^{-1}\|_F^2.$$

Let $\widetilde F=S_1^{-1}FS_2^{-1}$ and let $\widetilde F_k$ be a [truncated SVD](trunc-svd.md) retaining its $k$ largest singular values. List these values as $\widetilde\sigma_0\ge\widetilde\sigma_1\ge\cdots$, padded by zero beyond $\min(n,r)$. For every natural $k$,

$$\min_{\operatorname{rank}G\le k}\|F-G\|_V^2=\sum_{i\ge k}\widetilde\sigma_i^2,\qquad G^*=S_1\widetilde F_kS_2\text{ attains the minimum}.$$

For $k=0$, $G^*=0$ and the minimum is $\|F\|_V^2$. For $k\ge\min(n,r)$, $G^*=F$ and the minimum is zero. Empty row or column shapes are the trivial zero-matrix case. No general uniqueness assertion is made: a positive singular-value tie across the truncation cutoff can give multiple minimizers.

## Depends on

- [Kronecker product of matrices](../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)
- [Vectorization of a matrix](../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec.md)
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Square root by the continuous functional calculus](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)
- [Inverse of a square matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Whitening matrix](../chi-square-law-of-gaussian-projection-residuals/whitening.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Frob Sq](frob-sq.md)
- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Truncated singular value decomposition](trunc-svd.md)
- [Singular Seq](singular-seq.md)
- [Sum of squared singular values from index $k$ onward](singular-tail-sq.md)

## Proof depends on

- [Inverse of a Kronecker product](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv-kronecker.md)
- [Quadratic form of a Kronecker product on a vectorized matrix](../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker-quadratic-form-trace.md)
- [Trace of a product in either order](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [The inverse of a positive definite matrix is positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Positive definite matrices are positive semidefinite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-pos-semidef.md)
- [Positive elements are the squares of positive elements](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Positive square roots are unique](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)
- [Strict positivity of a matrix is positive definiteness](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/is-strictly-positive-iff-pos-def.md)
- [Strict positivity and the square root](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/strict-positivity-and-square-roots.md)
- [Inverse of the positive semidefinite square root](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-semidef-inv-sqrt.md)
- [Weighted Frob Sq eq frob Sq sqrt](../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/generalized-matrix-decomposition-biplot/weighted-frob-sq-eq-frob-sq-sqrt.md)
- [Rank whiten of pos Def](../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/generalized-matrix-decomposition-biplot/rank-whiten-of-pos-def.md)
- [Eckart–Young, best-approximation form](is-least-frobenius-sub-sq.md)
- [Minimum squared error under invertible left and right weights](is-least-frob-sq-whitened.md)
- [Rank of the truncated SVD is at most $k$](rank-trunc-svd-le.md)
- [Frobenius error of the truncated SVD](frobenius-sub-trunc-svd-sq.md)
- [Squared Frobenius norm](frob-sq-eq-norm-sq.md)
- [Squared Frobenius norm as the sum of all squared singular values](frob-sq-eq-sum-sq-singular-seq.md)
- [When a singular value vanishes](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values-eq-zero-iff-le-finrank-range.md)

## Expansion

- A settled statement. No source read states the theorem in this form. Leads: Manton, Mahony and Hua (2003), Theorem 3,
  p. 503, a minimizer, not the minimum value, for a weight $Q_1\otimes Q_2$ with symmetric positive definite factors;
  [Canonical optimal](../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/generalized-matrix-decomposition-biplot/canonical-optimal.md).
  The [whitening form](is-least-frob-sq-whitened.md) gives the minimum squared error for invertible left and right
  weights for all $k$ but does not specify the minimizer. The full statement also calls for $G^*$ in the original
  coordinates, the covariance norm identities, the endpoint cases and the possibility of nonuniqueness at a tie.

## Sources

- C. Eckart and G. Young, "The approximation of one matrix by another of lower rank", *Psychometrika* 1 (1936), 211–218, <https://doi.org/10.1007/BF02288367>, for the underlying approximation theorem.
- J. H. Manton, R. Mahony and Y. Hua, "The geometry of weighted low-rank approximations", *IEEE Transactions on Signal Processing* 51(2) (2003), 500–514, <https://doi.org/10.1109/TSP.2002.807002>, Theorem 3, p. 503, for the minimizer under a Kronecker-product weight.
- É. Harney, N. Patterson, D. Reich and J. Wakeley, "Assessing the performance of qpAdm: a statistical tool for studying population admixture", *Genetics* 217 (2021), iyaa045, <https://doi.org/10.1093/genetics/iyaa045>, rank-based motivation only, not a proof of this statement or a test-calibration claim.
