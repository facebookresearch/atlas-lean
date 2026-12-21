# Spacing equals the absolute difference of diagonal entries

The gap between the ordered
Hermitian eigenvalues of $\mathrm{diag}(x,y)$ is $|x-y|$, including when $x=y$.

## Sources

- Mathlib, [`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L168-L172), for the multiset of eigenvalues. The two-entry absolute-difference formula is proved here.
