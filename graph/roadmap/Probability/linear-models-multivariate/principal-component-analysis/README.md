# Principal component analysis

## Sample covariance

- [Sample mean of a data matrix column](col-mean.md)
- [Column-centered data matrix](center.md)
- [Unbiased sample covariance matrix](sample-cov.md)
- [Principal component scores](scores.md)
- [Centered columns sum to zero](sum-center.md)
- [Entries of the sample covariance matrix](sample-cov-apply.md)
- [Sample covariance matrix is symmetric](sample-cov-is-hermitian.md)
- [Sample covariance matrix is positive semidefinite](sample-cov-pos-semidef.md)
- [Trace of the sample covariance is the total sample variance](trace-sample-cov.md)
- [Principal component scores have sample mean zero](sum-scores.md)
- [Sample variance of scores is a quadratic form](sample-var-scores.md)

## Ordered spectral decomposition and the Rayleigh quotient

- [Eigenvalues of a symmetric matrix in decreasing order](ordered-eigenvalues.md)
- [Ordered orthonormal eigenbasis of a symmetric matrix](ordered-eigenbasis.md)
- [Rayleigh quotient of a matrix](rayleigh.md)
- [Ordered eigenvalues are decreasing](ordered-eigenvalues-antitone.md)
- [Ordered eigenbasis vectors are eigenvectors](mul-vec-ordered-eigenbasis.md)
- [Quadratic form expanded in the ordered eigenbasis](dot-product-mul-vec-eq-sum.md)
- [Ordered eigenvalues sum to the trace](sum-ordered-eigenvalues.md)
- [Eigenvalues of a positive semidefinite matrix are nonnegative](ordered-eigenvalues-nonneg.md)
- [Rayleigh quotient of an eigenvector is its eigenvalue](rayleigh-ordered-eigenbasis.md)
- [Hotelling's characterization of the principal axes](rayleigh-le-of-orthogonal.md)
- [Lower bound on the Rayleigh quotient for orthogonal directions](le-rayleigh-of-orthogonal.md)
- [Courant–Fischer min–max, matrix form](exists-le-rayleigh-of-finrank.md)
- [Courant–Fischer max–min, matrix form](exists-rayleigh-le-of-finrank.md)

## Proportion of variance explained

- [Proportion of variance explained by principal components](variance-explained.md)
- [Proportion of variance explained is nonnegative](variance-explained-nonneg.md)
- [Proportion of variance explained is at most one](variance-explained-le-one.md)
- [More components explain more variance](variance-explained-mono.md)
- [All components explain all of the variance](variance-explained-of-le.md)

## Eckart–Young in the Frobenius norm

- [Right singular vectors of a matrix](right-singular-basis.md)
- [Truncated singular value decomposition](trunc-svd.md)
- [Rank of the truncated SVD is at most k](rank-trunc-svd-le.md)
- [Frobenius error of the truncated SVD](frobenius-sub-trunc-svd-sq.md)
- [Eckart–Young (Frobenius norm)](sum-sq-singular-values-le-frobenius-sub.md)
- [Eckart–Young, best-approximation form](is-least-frobenius-sub-sq.md)
- [Eckart–Young, uniqueness](eq-trunc-svd-of-frobenius-sub-sq-le.md)
- [Best low-rank approximation in a Kronecker covariance norm](kronecker-weighted-low-rank-approximation.md)
- [Frob Sq](frob-sq.md)
- [Squared Frobenius norm](frob-sq-eq-norm-sq.md)
- [Singular Seq](singular-seq.md)
- [Singular Tail Sq](singular-tail-sq.md)
- [Eckart–Young, attainment](exists-rank-le-frob-sq-sub-eq.md)
- [Frob Sq eq sum sq singular Seq](frob-sq-eq-sum-sq-singular-seq.md)
- [Whitening form](is-least-frob-sq-whitened.md)

## Centralized concordance of a finite data matrix

- [Sum standardized](sum-standardized.md)
- [Energy standardized](energy-standardized.md)
- [Frob Sq standardized](frob-sq-standardized.md)
- [Gram eq pearson](gram-eq-pearson.md)
- [Gram properties](gram-properties.md)
- [Covariance standardized](covariance-standardized.md)
- [Cci eq gram](cci-eq-gram.md)
- [Cci eq variance Explained](cci-eq-variance-explained.md)
- [Cci bounds](cci-bounds.md)
- [Cci eq one iff rank](cci-eq-one-iff-rank.md)
- [Perfect iff signed](perfect-iff-signed.md)
- [Signed iff rank](signed-iff-rank.md)
- [Cci eq one iff perfect](cci-eq-one-iff-perfect.md)
- [Raw affine of perfect](raw-affine-of-perfect.md)
- [Raw rank le two](raw-rank-le-two.md)
- [Raw top two ratio](raw-top-two-ratio.md)
- [Admissible affine](admissible-affine.md)
- [Abs pearson affine](abs-pearson-affine.md)
- [Cci affine](cci-affine.md)
- [Centered ranks](centered-ranks.md)
- [Perfect spectrum](perfect-spectrum.md)

## Related topics

- [Singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/README.md)
- [Eckart–Young theorem in operator norm](../../../Analysis/operator-theory/eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md)
- [Power iteration and the Rayleigh quotient](../../../LinearAlgebra/eigenvalues-and-canonical-forms/power-iteration-and-the-rayleigh-quotient/README.md)
- [Kernel principal component analysis](../kernel-principal-component-analysis/README.md): principal component analysis in a feature space, reduced to the eigenproblem of the kernel matrix.
