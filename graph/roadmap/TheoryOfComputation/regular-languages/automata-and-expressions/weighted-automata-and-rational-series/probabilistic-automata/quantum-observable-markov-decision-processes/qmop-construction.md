# The measurement-occurrence construction

Let $K_1,\ldots,K_m$ be $d\times d$ Kraus matrices of a measurement, so $\sum_{i=1}^m K_i^\dagger K_i=I_d$. The data $Q(K)$ constructed from this measurement use $\mathbb C^{d+1}$, with last standard basis vector $e$, initial state $\rho_0=I_{d+1}/(d+1)$ and goal $\rho_g=ee^\dagger$.

There is an action $i$ for each $K_i$. Each action has $d+2$ observation labels. Its last Kraus matrix is $B_i=K_i\oplus 0$, where the zero block is one-dimensional. To specify the other matrices, choose an orthonormal eigendecomposition

$$
I_{d+1}-B_i^\dagger B_i=\sum_{j=1}^{d+1} z^i_j v^i_j(v^i_j)^\dagger.
$$

The matrix on the left is $(\sum_{h\ne i}K_h^\dagger K_h)\oplus 1$, so its eigenvalues $z^i_j$ are nonnegative. The Kraus matrix for observation $j\le d+1$ is $\sqrt{z^i_j}\,e(v^i_j)^\dagger$; a zero eigenvalue gives the zero matrix. The first $d+1$ observations are labeled “at goal” and the last “not at goal.”

## Depends on

- [Goal quantum observable Markov decision processes](goal-qomdp.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Eigenvalues of a positive semidefinite operator are nonnegative](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/peierls-and-klein-inequalities/eigenvalues-nonneg-of-forall-nonneg-inne.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Definition 5.
