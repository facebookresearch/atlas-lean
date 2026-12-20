# Spectrum as the zero set of the characteristic polynomial

Let $A$ be a square matrix over a field $K$ with a finite row and column index set with decidable equality. A scalar $a\in K$ belongs to the spectrum of $A$ (meaning that $aI-A$ is not invertible, where $I$ is the identity matrix) if and only if $a$ is a root of the characteristic polynomial of $A$. When the index type is empty, the characteristic polynomial is $1$ and the spectrum is empty.

Source: Mathlib, [`Matrix.mem_spectrum_iff_isRoot_charpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Eigs.lean#L83 "Matrix.mem_spectrum_iff_isRoot_charpoly").
