# Berry connection, Berry curvature and first Chern number of a two-dimensional Bloch band

For a smooth isolated rank-$1$ Bloch band over the two-dimensional Brillouin torus $\mathbb{T}^2$, the Berry connection $\mathcal{A}(\mathbf{k}) = i\langle u|\nabla_{\mathbf{k}} u\rangle$ yields a gauge-invariant Berry curvature $\Omega(\mathbf{k})$ whose normalized integral over $\mathbb{T}^2$ is an integer first Chern number.

Let $\mathbb{T}^2 = \mathbb{R}^2 / \Lambda^*$ be the two-dimensional Brillouin torus of a planar Bravais lattice, and let $H(\mathbf{k}) \in C^\infty(\mathbb{T}^2; \mathrm{Herm}(\mathbb{C}^N))$ be a smooth family of $N\times N$ Hermitian Bloch matrices ($N \ge 2$) possessing an isolated simple eigenvalue $E_\alpha(\mathbf{k})$ separated by a strictly positive spectral gap from all other eigenvalues across $\mathbb{T}^2$. Let $P_\alpha(\mathbf{k})$ be the smooth rank-$1$ orthogonal eigenprojection onto the $\alpha$-th band.

**1. Berry connection (local gauge).** On any open patch $U \subseteq \mathbb{T}^2$ admitting a smooth unit eigenvector section $|u_\alpha(\mathbf{k})\rangle \in \mathbb{C}^N$ (so $P_\alpha = |u_\alpha\rangle\langle u_\alpha|$), the real-valued **Berry connection** one-form is

$$
\mathcal{A}_\alpha(\mathbf{k}) = i\langle u_\alpha(\mathbf{k})|\nabla_{\mathbf{k}} u_\alpha(\mathbf{k})\rangle.
$$

Under a smooth local $U(1)$ gauge change $|u_\alpha\rangle \mapsto e^{i\chi}|u_\alpha\rangle$, the connection transforms as

$$
\mathcal{A}_\alpha(\mathbf{k}) \mapsto \mathcal{A}_\alpha(\mathbf{k}) - \nabla_{\mathbf{k}}\chi(\mathbf{k}).
$$

**2. Gauge-invariant Berry curvature.** The **Berry curvature** is the globally defined smooth real scalar field on $\mathbb{T}^2$:

$$
\Omega_\alpha(\mathbf{k}) = \partial_{k_x}\mathcal{A}_{\alpha,y}(\mathbf{k}) - \partial_{k_y}\mathcal{A}_{\alpha,x}(\mathbf{k}) = -2\operatorname{Im}\langle \partial_{k_x} u_\alpha | \partial_{k_y} u_\alpha \rangle = i\operatorname{tr}\!\Big(P_\alpha\,[\partial_{k_x} P_\alpha, \partial_{k_y} P_\alpha]\Big).
$$

**3. First Chern number.** The **first Chern number** of band $\alpha$ is

$$
C_\alpha = \frac{1}{2\pi}\int_{\mathbb{T}^2} \Omega_\alpha(\mathbf{k})\,d^2 k \in \mathbb{Z}.
$$

Its integrality follows from Stokes' theorem on patch boundaries where transition phases $e^{i\chi_{ij}}$ wind an integer number of times around $S^1$; $C_\alpha \ne 0$ obstructs the existence of a globally smooth periodic Bloch gauge on $\mathbb{T}^2$. Moreover, when all $N$ bands are isolated and simple across $\mathbb{T}^2$, their Chern numbers sum to zero: $\sum_{\alpha=1}^N C_\alpha = 0$.

## Context

Graduate geometric and topological invariant of two-dimensional periodic Bloch bands, generalizing the one-dimensional Zak phase to a quantized Chern class over the Brillouin torus.

## Depends on

- [First Brillouin zone](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/first-brillouin-zone.md)

## Proof depends on

None.

## Expansion

Verify reality of $\mathcal{A}_\alpha$ by differentiating $\langle u_\alpha|u_\alpha\rangle = 1$, check the gauge-transformation law and equivalence of the curl formula with the projector commutator trace, and deduce $C_\alpha \in \mathbb{Z}$ from transition-function winding on a finite good cover of $\mathbb{T}^2$.

## Sources

- M. V. Berry, "Quantal phase factors accompanying adiabatic changes", *Proceedings of the Royal Society of London A* 392, 45–57 (1984), [doi.org](https://doi.org/10.1098/rspa.1984.0023).
- B. Simon, "Holonomy, the Quantum Adiabatic Theorem, and Berry's Phase", *Physical Review Letters* 51, 2167–2170 (1983), [doi.org](https://doi.org/10.1103/PhysRevLett.51.2167).
- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Chapter 2, Sections 2.2–2.3, [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
