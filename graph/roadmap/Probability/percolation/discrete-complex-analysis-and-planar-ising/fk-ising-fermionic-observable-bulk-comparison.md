# Bulk comparison for the critical FK-Ising fermionic observable

Fix a uniform angle bound for the underlying isoradial graphs. Let $(\Omega_\diamond^\delta;a^\delta,b^\delta)$ be a simply connected discrete Dobrushin domain of mesh $\delta>0$, and write $\Omega^\delta$ for its polygonal domain. Use the fermionic observable $F^\delta$ in the normalization of the discrete boundary value problem in Section 4 of Chelkak and Smirnov: its discrete real primitive has boundary values $0$ on $(a^\delta b^\delta)$ and $1$ on $(b^\delta a^\delta)$ after the prescribed boundary completion. This is the normalized observable, not an extra rescaling of it.

Let $\Phi_\delta$ be the conformal map from $\Omega^\delta$ onto the strip $\mathbb R\times(0,1)$ that sends $a^\delta$ to the left end and $b^\delta$ to the right end. For every fixed $0<r<R$ there exists $\varepsilon(\delta,r,R)\to0$ as $\delta\downarrow0$ such that, when the rhombus center $z^\delta$ satisfies $B(z^\delta,r)\subset\Omega^\delta\subset B(z^\delta,R)$,

$$
|F^\delta(z^\delta)-f^\delta(z^\delta)|\le\varepsilon(\delta,r,R),\qquad (f^\delta)^2=\Phi_\delta',
$$

with a suitable sign of the holomorphic square root $f^\delta$. Here $B(z,r)$ is the open Euclidean disk of radius $r$ centered at $z$. The error bound is uniform in the shapes of the domains and the isoradial graphs with the given angle bound. The sign can be chosen consistently within a connected component of the $r$-interior, where the distance to the boundary is at least $r$. The comparison uses the conformal map of the corresponding polygonal domain at each mesh, rather than presupposing a fixed limiting domain.

## Depends on

- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md).
- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Proof depends on

- [Interior estimates for an s-holomorphic function from its primitive](s-holomorphic-interior-estimates-from-primitive.md).
- [Harmonic-measure comparison for the normalized FK-Ising primitive](fk-ising-primitive-harmonic-measure-comparison.md).
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Sources

- D. Chelkak and S. Smirnov, [*Universality in the 2D Ising model and conformal invariance of fermionic observables*](https://doi.org/10.1007/s00222-011-0371-2), *Invent. Math.* 189 (2012), 515–580, §4, Theorem 4.3 and Remark 4.4; read in [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2).
