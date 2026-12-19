# Pauli bound on one-particle occupations

Let $N,q\ge 1$ be integers. Take any trace-one mixed state $\Gamma$ of $N$ fermions with $q$ spin states and finite kinetic energy $T_\Gamma$, with spectral weights $p_j$ and unit wave functions $\Psi_j$. On $H=L^2(\mathbb R^3;\mathbb C^q)$ form the one-particle density matrix with kernel

$$
\gamma_\Gamma(x,y)=N\sum_j p_j\int\Psi_j(x,X')\overline{\Psi_j(y,X')}\,dX'.
$$

Here $x,y$ include spin and $X'$ contains the remaining $N-1$ space-spin coordinates, integrated in space and summed over spin. For $N=1$ the integral is the product itself.

Then $\gamma_\Gamma$ is trace class and satisfies

$$
0\le\gamma_\Gamma\le I_H,\qquad \operatorname{Tr}\gamma_\Gamma=N,\qquad
\operatorname{Tr}((-\Delta)\gamma_\Gamma)=T_\Gamma.
$$

The order is quadratic-form order, so no normalized spin-orbital has occupation greater than one. Take an orthonormal system of eigenvectors $u_k$ spanning the support of $\gamma_\Gamma$, with corresponding eigenvalues $n_k>0$. The last trace is the sum of kinetic forms, not a requirement of two derivatives on the orbitals:

$$
\operatorname{Tr}((-\Delta)\gamma_\Gamma)
=\sum_k n_k\sum_{s=1}^q\int_{\mathbb R^3}|\nabla u_k(r,s)|^2\,dr.
$$

## Depends on

- [Density and kinetic energy of a fermionic ensemble](fermionic-ensemble-density.md).
- [The trace-class ideal and its trace](../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md).

## Proof depends on

- [Antisymmetrized products and exclusion](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md): repeated orbitals in antisymmetric products.
- [Spectral theorem for compact self-adjoint operators](../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): the occupation numbers and orbitals.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, [*Universal Functionals in Density Functional Theory*](https://arxiv.org/abs/1912.10424v4), arXiv:1912.10424v4, §2.2 after (9) and §4.1, pp. 16–17, between (31) and (32). Both sides of their kinetic trace identity use a factor $1/2$ omitted here.
- R. L. Frank, [*The Lieb–Thirring inequalities: recent results and open problems*](https://arxiv.org/abs/2007.09326v1), survey, arXiv:2007.09326v1, §2, proof of Corollary 6, (10)–(11), for the occupation bound in the spinless pure-state case.
