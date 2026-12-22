# Polynomial root tests for eigenvalues

For an endomorphism $f$ of a finitely generated torsion-free module over a commutative integral domain $R$, a scalar $a\in R$ is an eigenvalue of $f$ if and only if the minimal polynomial of $f$ over $R$ vanishes at $a$. Here an eigenvalue has a nonzero vector $v$ satisfying $f(v)=av$. On the zero module there are no nonzero eigenvectors and the minimal polynomial is $1$, so neither side holds for any scalar.

## Idea

An annihilating polynomial applied to an eigenvector acts by its value at the eigenvalue. Conversely, factoring the minimal polynomial at a root leaves a smaller polynomial that cannot already annihilate the entire module.

## Statements

- [The minimal polynomial detects eigenvalues](the-minimal-polynomial-detects-eigenvalues.md)
- [Spectrum as the zero set of the characteristic polynomial](spectrum-as-the-zero-set-of-the-characteristic-p.md): the analogous root criterion for the characteristic polynomial of a finite square matrix over a field.
