# Ground-state Néel order in spin-$1/2$ cubic Heisenberg antiferromagnets

The spin-$\tfrac12$ Heisenberg antiferromagnet on the three-dimensional cubic lattice has Néel order in its ground state, including when one coordinate coupling is weakened to any factor $r\in[0.16,1]$.

On an even periodic cubic torus $\Lambda_L$, let

$$
H_{L,r}
=
\sum_{x\in\Lambda_L}
\left(
\mathbf S_x\cdot\mathbf S_{x+e_1}
+
\mathbf S_x\cdot\mathbf S_{x+e_2}
+
r\,\mathbf S_x\cdot\mathbf S_{x+e_3}
\right),
\qquad 0\le r\le1,
$$

with spin $S=\tfrac12$. Let $\langle\cdot\rangle_{0,r}$ be the finite-volume ground-state expectation, let $\Lambda_L^*=(2\pi/L)\{0,1,\ldots,L-1\}^3$ with momenta interpreted modulo $2\pi$, and define

$$
g_{L,r}(q)
=
\left\langle\widehat S_L^3(-q)\widehat S_L^3(q)\right\rangle_{0,r},
\qquad
\widehat S_L^3(q)=|\Lambda_L|^{-1/2}
\sum_{x\in\Lambda_L}e^{-iq\cdot x}S_x^3.
$$

Let $Q=(\pi,\pi,\pi)$. In every weak limit, along even $L\to\infty$, of the measures $|\Lambda_L|^{-1}\sum_{q\in\Lambda_L^*}g_{L,r}(q)\,\delta_q$, write $m_r^2$ for the coefficient of the point mass at $Q$.

**Theorem (Kennedy–Lieb–Shastry, 1988).** For every $r\in[0.16,1]$,

$$
m_r^2>0.
$$

Thus the anisotropic model has ground-state Néel order throughout this interval; in particular, the isotropic three-dimensional model $r=1$ has ground-state Néel order.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): spin-$\tfrac12$ nearest-neighbor Heisenberg antiferromagnet

## Proof depends on

- [Odd-sublattice $\pi$-rotation of the Heisenberg antiferromagnet](odd-sublattice-pi-rotation-for-heisenberg-antiferromagnet.md): real ferromagnetic form after sublattice rotation
- [Quantum reflection positivity and Gaussian domination](quantum-reflection-positivity-and-gaussian-domination.md): isotropic ($r=1$) Gaussian-domination input
- **Anisotropic susceptibility bound:** the $r$-weighted version of the ground-state Gaussian-domination bound (Kennedy–Lieb–Shastry eqs. (14)–(25), pp. 1025–1029)
- **Directional energy comparison:** $0\le p_3\le p_1$ for the cubic tori (Kennedy–Lieb–Shastry, p. 1026)
- **Ground-state spectral bridge:** the Cauchy–Schwarz estimate of eq. (12) (Kennedy–Lieb–Shastry, p. 1025)
- **Energy bounds and constrained maximization:** $(2+r)/4\le e_0^r\le(3+r)/4$ and the maximization in eqs. (8)–(9) (Kennedy–Lieb–Shastry, p. 1023)

## Sources

- T. Kennedy, E. H. Lieb, and B. S. Shastry, "Existence of Néel order in some spin-$1/2$ Heisenberg antiferromagnets", *Journal of Statistical Physics* 53 (1988), 1019–1030, abstract and pp. 1021–1029, eqs. (1)–(25), [doi:10.1007/BF01023854](https://doi.org/10.1007/BF01023854).
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Springer, 2020, Chapter 4, §4.1 (isotropic ground-state case), [doi:10.1007/978-3-030-41265-4](https://doi.org/10.1007/978-3-030-41265-4).
