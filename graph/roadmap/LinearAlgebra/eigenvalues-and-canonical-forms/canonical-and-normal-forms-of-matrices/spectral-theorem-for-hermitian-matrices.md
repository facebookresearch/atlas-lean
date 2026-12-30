# Spectral theorem for Hermitian matrices

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $A$ be a square matrix over $\mathbb{K}$
whose rows and columns are indexed by a finite set $n$ with decidable equality. Write $A^*$ for
the conjugate transpose of $A$ (the transpose when $\mathbb{K} = \mathbb{R}$), and suppose that $A$
is Hermitian, $A^* = A$; for $\mathbb{K} = \mathbb{R}$ this says that $A$ is real symmetric. Let
$(u_j)_{j \in n}$ be the orthonormal basis of $\mathbb{K}^n$, for its standard inner product, made of
eigenvectors of $A$ that Mathlib fixes (`Matrix.IsHermitian.eigenvectorBasis`), with real
eigenvalues $\lambda_j$, so that $A u_j = \lambda_j u_j$, and let $U$ be the matrix whose $j$-th column is $u_j$. Then $U$ is unitary, $U^* U = U U^* = I$, and

$$A = U \operatorname{diag}(\lambda_j)_{j \in n}\, U^* .$$

For $\mathbb{K} = \mathbb{R}$: every real symmetric matrix is $U \Lambda U^{\mathsf T}$ for a real
orthogonal matrix $U$ ($U^{\mathsf T} U = U U^{\mathsf T} = I$) and a real diagonal matrix
$\Lambda$. For an empty index set both sides are the empty matrix.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Appendix A.5, Theorem A.20, p. 374 (real case).
- S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, Section 7B, 7.29, p. 245 (real case).
- [Spectral theorem for Hermitian matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143 "Matrix.IsHermitian.spectral_theorem").
