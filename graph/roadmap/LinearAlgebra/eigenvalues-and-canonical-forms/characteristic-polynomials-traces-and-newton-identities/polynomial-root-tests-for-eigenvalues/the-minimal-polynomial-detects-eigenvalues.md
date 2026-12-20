# The minimal polynomial detects eigenvalues

For an endomorphism $f$ of a finitely generated torsion-free module over a commutative integral domain $R$, a scalar $a\in R$ is an eigenvalue of $f$ if and only if the minimal polynomial of $f$ over $R$ vanishes at $a$. Here an eigenvalue has a nonzero vector $v$ satisfying $f(v)=av$. On the zero module there are no nonzero eigenvectors and the minimal polynomial is $1$, so neither side holds for any scalar.

Source: Mathlib, [`Module.End.hasEigenvalue_iff_isRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Minpoly.lean#L98 "Module.End.hasEigenvalue_iff_isRoot").
