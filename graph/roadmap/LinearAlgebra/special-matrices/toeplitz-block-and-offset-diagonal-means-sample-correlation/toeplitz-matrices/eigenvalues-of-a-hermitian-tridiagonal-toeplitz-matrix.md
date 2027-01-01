# Eigenvalues of a Hermitian tridiagonal Toeplitz matrix

Let $n\ge1$, $a\in\mathbb R$ and $b\in\mathbb C$, and let $A$ be the Hermitian $n\times n$ matrix with the entries $a$ on the diagonal, $b$ directly above it, $\overline b$ directly below it, and $0$ elsewhere. The eigenvalues of $A$, with multiplicity, are

$$
a+2|b|\cos\frac{k\pi}{n+1},\qquad k=1,\dots,n .
$$

The smallest one is $a-2|b|\cos\frac{\pi}{n+1}$. So $A$ is positive semidefinite if and only if $a\ge2|b|\cos\frac{\pi}{n+1}$.

## Depends on

- [Toeplitz matrix](is-toeplitz-matrix.md), here with complex entries

## Proof depends on

- [Hückel eigenvectors of a path graph](../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvector.md), for real $b\ge0$
- [Path sine modes are nonzero](../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-sine-mode-ne-zero.md)
- [Positivity iff spectrum nonnegative](../../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/positive-iff-spectrum-nonneg.md)

## Expansion

A diagonal unitary matrix changes $b$ into $|b|$. Look for the formula in a textbook on matrices and cite it with an exact locator.

## Sources

- A. Böttcher and S. M. Grudsky, *Spectral Properties of Banded Toeplitz Matrices*, SIAM, 2005, Chapter 2, for tridiagonal Toeplitz matrices, as background.

The proof is derived here.
