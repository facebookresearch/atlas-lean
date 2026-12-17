# Duhamel infrared bound for the Heisenberg antiferromagnet

The Duhamel spin correlations of the nearest-neighbor quantum Heisenberg antiferromagnet are bounded away from the staggered momentum by the reciprocal lattice dispersion.

Let $\Lambda_L=\mathbb{T}_L^d$ be a periodic hypercubic torus of even side $L$, let $e_1,\ldots,e_d$ be its coordinate directions, and take the unit-coupling finite-volume Hamiltonian

$$
H_L
=
\sum_{x\in\Lambda_L}\sum_{j=1}^d
\mathbf S_x\cdot\mathbf S_{x+e_j}.
$$

Here the oriented sum is the Dyson–Lieb–Simon convention, including both occurrences of a periodic bond when $L=2$. Let

$$
\Lambda_L^*=\frac{2\pi}{L}\{0,1,\ldots,L-1\}^d,
$$

with momenta interpreted modulo $2\pi$. For $a\in\{1,2,3\}$ and $k\in\Lambda_L^*$, set

$$
\widehat S_L^a(k)
=
|\Lambda_L|^{-1/2}\sum_{x\in\Lambda_L} e^{-ik\cdot x}S_x^a,
\qquad
b_L^a(k)
=
\big(\widehat S_L^a(-k),\widehat S_L^a(k)\big)_{\beta,H_L}.
$$

Write $\pi_d=(\pi,\ldots,\pi)$ and

$$
E(k)=\sum_{j=1}^d(1-\cos k_j),
\qquad
E'(k)=\sum_{j=1}^d(1+\cos k_j)=E(k+\pi_d).
$$

**Theorem (Dyson–Lieb–Simon, 1978).** For every $\beta>0$ and every $k\in\Lambda_L^*\setminus\{\pi_d\}$,

$$
\sum_{a=1}^3 b_L^a(k)
\le
\frac{3}{2\beta E'(k)}.
$$

By spin-rotation invariance, the three summands are equal, so each component satisfies

$$
b_L^a(k)\le \frac{1}{2\beta E'(k)}.
$$

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): finite-torus Heisenberg antiferromagnet and spin operators
- [Duhamel two-point function for finite quantum systems](duhamel-two-point-function.md): Duhamel two-point function $(\cdot,\cdot)_{\beta,H_L}$

## Proof depends on

- [Odd-sublattice $\pi$-rotation of the Heisenberg antiferromagnet](odd-sublattice-pi-rotation-for-heisenberg-antiferromagnet.md): real/imaginary coupling form of the rotated antiferromagnet
- [Quantum reflection positivity and Gaussian domination](quantum-reflection-positivity-and-gaussian-domination.md): Gaussian domination for the rotated finite-torus model

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, Theorem 4.1, eqs. (42)–(44), and Theorem 6.1 with its proof, pp. 365–366, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
