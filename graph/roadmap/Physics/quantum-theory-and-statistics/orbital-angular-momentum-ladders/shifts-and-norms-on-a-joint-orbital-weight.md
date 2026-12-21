# Shifts and norms on a joint orbital weight

Suppose $\psi\in\mathcal H_{\ell,m}$ and $\|\psi\|_2=1$. The raised and lowered vectors lie in $\mathcal H_{\ell,m+1}$ and $\mathcal H_{\ell,m-1}$, respectively, and

$$\|L_+\psi\|_2^2=\ell(\ell+1)-m(m+1),\qquad
\|L_-\psi\|_2^2=\ell(\ell+1)-m(m-1).$$

A ladder vector can be zero. At $m=\ell$ raising annihilates the vector, and at $m=-\ell$ lowering annihilates it.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Finite-degree spaces for orbital angular momentum](finite-degree-spaces-for-orbital-angular-momentum.md): the starting vector and both ladder images can be treated on a common finite-degree space.

## Expansion

Attach the commutators (8.24), (8.26) and the adjoint-product calculation (8.28)–(8.29) on the polynomial Gaussian domain, p. 211.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223), AMS Graduate Studies in Mathematics 157, §8.2, pp. 210–212, (8.21), (8.24)–(8.29) and the inequalities following (8.29); the norm formula is stated here for unit vectors.
- [Raising shifts the third component](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum/DimThree.lean#L251 "QuantumMechanics.angularMomentumZ_commutation_raising"): Physlib proves the commutators for raising and lowering in physical units (lines 251–269); these give the shifts, not the normalized eigenfunctions.
