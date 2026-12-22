# Negative Coulomb trial states by spatial dilation

Let $H^{(1)}=-\Delta-\gamma/|x|$ on $H^2(\mathbb R^3)$, with $\gamma>0$. For a nonzero smooth $\psi$ compactly supported away from the origin and normalized in $L^2$, set $\psi_s=U(s)\psi$. Its energy is

$$\langle\psi_s,H^{(1)}\psi_s\rangle=e^{-2s}T_\psi+e^{-s}V_\psi,$$

where $V_\psi$ is computed with the attractive Coulomb multiplier. This is negative for sufficiently large $s$. The expansion parameters can be chosen in a sequence $s_j\to+\infty$ so that these negative-energy trial functions have pairwise disjoint supports.

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md)
- [Schrödinger sums with a degree-minus-one perturbation](schrodinger-sums-with-a-degree-minus-one-perturbation.md)
- [The Coulomb multiplier on its maximal domain](maximal-coulomb-multiplier.md)
- [Affine precomposition of a test function](../../../Analysis/distributions/test-function-pullbacks/affine-precomp.md)

## Proof depends on

- [Dilation of the one-electron Hamiltonian](dilation-of-the-one-electron-hamiltonian.md)
- [The unitary dilation group and its generator](the-unitary-dilation-group-and-its-generator.md)
- [Support of an affine test-function pullback](../../../Analysis/distributions/test-function-pullbacks/tsupport-affine-precomp-clm.md): positive dilation expands the compact support annulus; one can space the scale parameters to separate successive annuli.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=272), §10.2, proof of Corollary 10.5, p. 260: the energy with weights $e^{-2s}$ and $e^{-s}$ and the choice of disjoint supports. With the convention (10.8)–(10.10) on p. 259, these expanding trial states are $U(s)\psi$ in $\mathbb R^3$, correcting the sign in the preceding choice of trial vector and using the dimension of (10.5).
