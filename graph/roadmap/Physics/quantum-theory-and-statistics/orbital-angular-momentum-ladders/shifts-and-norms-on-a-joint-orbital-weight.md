# Shifts and norms on a joint orbital weight

Suppose $\psi\in\mathcal H_{\ell,m}$ and $\|\psi\|_2=1$. The raised and lowered vectors lie in $\mathcal H_{\ell,m+1}$ and $\mathcal H_{\ell,m-1}$, respectively, and

$$\|L_+\psi\|_2^2=\ell(\ell+1)-m(m+1),\qquad
\|L_-\psi\|_2^2=\ell(\ell+1)-m(m-1).$$

A ladder vector can be zero. At $m=\ell$ raising annihilates the vector, and at $m=-\ell$ lowering annihilates it.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Finite-degree spaces for orbital angular momentum](finite-degree-spaces-for-orbital-angular-momentum.md): the starting vector and both ladder images can be treated on a common finite-degree space.
- [Commutation and ladder product identities for orbital angular momentum](orbital-angular-momentum-commutation-and-ladder-identities.md)

## Expansion

- Prove that on the polynomial Gaussian domain $[L_3, L_\pm] = \pm L_\pm$, $[L^2, L_\pm] = 0$, $L^2 = L_3^2 \pm L_3 + L_\mp L_\pm$ and $\langle L_\pm \phi, \psi \rangle = \langle \phi, L_\mp \psi \rangle$ ([Commutation and ladder product identities for orbital angular momentum](orbital-angular-momentum-commutation-and-ladder-identities.md)).
- Prove that for every $\psi \in \mathcal{H}_{\ell, m}$, $\|L_\pm \psi\|_2^2 = \langle \psi, L_\mp L_\pm \psi \rangle$ (Teschl, 2014, Section 8.2, p. 211, (8.29)).
- Prove that for every $\psi \in \mathcal{H}_{\ell, m}$, $\langle \psi, L_\mp L_\pm \psi \rangle = (\ell(\ell + 1) - m(m \pm 1))\|\psi\|_2^2$ (Teschl, 2014, Section 8.2, p. 211, (8.28)–(8.29)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223), AMS Graduate Studies in Mathematics 157, §8.2, pp. 210–212, (8.21), (8.24)–(8.29) and the inequalities following (8.29); the norm formula is stated here for unit vectors.
- [Raising shifts the third component](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum/DimThree.lean#L251 "QuantumMechanics.angularMomentumZ_commutation_raising"): Physlib proves the commutators for raising and lowering in physical units (lines 251–269); these give the shifts, not the normalized eigenfunctions.
