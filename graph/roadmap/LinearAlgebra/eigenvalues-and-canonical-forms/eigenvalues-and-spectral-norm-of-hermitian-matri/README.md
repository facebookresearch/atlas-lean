# Eigenvalues and spectral norm of Hermitian matrices

The eigenvalues of a Hermitian matrix are real; the largest and smallest, $\lambda_{\max}$ and $\lambda_{\min}$, control its spectral norm and its semidefinite order. Standard matrix functions $f(A)$ act on the eigenvalues, so $\operatorname{tr} f(A) = \sum_i f(\lambda_i)$. For the exponential this gives $e^{\theta\lambda_{\max}(A)} \le \operatorname{tr} e^{\theta A}$, the deterministic input to the matrix Laplace transform method of matrix concentration.

- [Largest and smallest eigenvalues of a Hermitian matrix](largest-and-smallest-eigenvalues/README.md)
- [Trace exponential of a Hermitian matrix](trace-exponential/README.md)
- [Hermitian dilation](hermitian-dilation/README.md)
- [Dot Product orthonormal Basis](dot-product-orthonormal-basis.md)
- [Resolution of the identity](sum-vec-mul-vec-orthonormal-basis.md)
- [Vec Mul Vec orthonormal Basis mul](vec-mul-vec-orthonormal-basis-mul.md)
- [Sum smul vec Mul Vec mul](sum-smul-vec-mul-vec-mul.md)
- [Powers along an orthonormal basis](sum-smul-vec-mul-vec-pow.md)
- [Spectral decomposition along an orthonormal eigenbasis](eq-sum-smul-vec-mul-vec-of-mul-vec-eq.md)
- [The Neumann series along an orthonormal basis](has-sum-pow-succ-sum-smul-vec-mul-vec.md)
- [The resolvent at `1` along an orthonormal basis](inv-one-sub-sum-smul-vec-mul-vec.md)
- [A generalized inverse of an invertible matrix is its inverse](eq-nonsing-inv-of-mul-mul-eq-self.md)
- [Deflation by a vector](deflation.md)
- [Is Hermitian deflation](is-hermitian-deflation.md)
- [A unit eigenvector for a simple dominant eigenvalue `1`](is-simple-dominant-unit-eigenvector.md)
- [The deflation does not depend on the sign of `ψ`](deflation-eq-of-mul-vec-eq-self.md)
- [Deflation mul Vec self](deflation-mul-vec-self.md)
- [The eigenvalues of the deflation lie in `(-1, 1)`](abs-lt-one-of-mul-vec-deflation.md)
- [Abs eigenvalues deflation lt one](abs-eigenvalues-deflation-lt-one.md)
- [The spectrum of the deflation lies in `(-1, 1)`](spectrum-deflation-subset.md)
- [The spectral radius of the deflation is `< 1`](spectral-radius-deflation-lt-one.md)
- [The spectral radius of the deflation is `< 1`](spectral-radius-map-of-real-deflation-lt.md)
- [`I - Ã` is invertible](is-unit-one-sub-deflation.md)
- [The eigenbasis of `A` around `ψ`](exists-eigenbasis-index.md)
- [The deflation along an orthonormal eigenbasis of `A`](deflation-mul-vec-eigenbasis.md)
- [The deflated Neumann series in spectral form](exists-spectral-deflation.md)
- [The deflated Neumann series converges to `(I - Ã)⁻¹ - I`](has-sum-pow-succ-deflation.md)
- [Tsum pow succ deflation](tsum-pow-succ-deflation.md)
- [Row distances along an orthonormal basis](sum-sq-sub-rows-sum-smul-vec-mul-vec.md)

## Related topics

- [Determinant of the matrix exponential](../../determinants-and-matrix-identities/exponential-of-a-matrix/matrix-exponential/README.md)
- [Matrix concentration inequalities](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/README.md)
- [Eigenvalue inequalities and perturbation](../../../Analysis/operator-theory/eigenvalue-inequalities/README.md)
