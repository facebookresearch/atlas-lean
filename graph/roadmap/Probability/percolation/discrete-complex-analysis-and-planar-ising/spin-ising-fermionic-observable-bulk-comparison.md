# Bulk comparison for the critical spin-Ising fermionic observable

Fix $0<r<R$, $s,t>0$, and a uniform angle bound for the underlying isoradial graphs. Let $(\Omega_\diamond^\delta;a^\delta,b^\delta)$ be a simply connected discrete Dobrushin domain of mesh $\delta>0$ with polygonal domain $\Omega^\delta\subset B(0,R)$. Use the target geometry of equation (5.3): $\Omega_\diamond^\delta$ contains the discretization of $(-s,s)\times(0,t)$, its boundary away from $a^\delta$ contains that rectangle's lower side, and $b^\delta$ is the boundary site closest to $0$. Write $\widetilde\Omega^\delta$ for the polygonal domain with that lower boundary polyline replaced by $[-s,s]$.

Let $F^\delta$ be the spin-Ising fermionic observable in the normalization of Section 5: it is s-holomorphic inside, lies in the real line of the inverse square root of the counterclockwise boundary tangent at each boundary site other than $a^\delta$, and at $b^\delta$ equals the value there of the [discrete half-plane normalizer](spin-ising-discrete-half-plane-normalizer.md) on a half-plane discretization that agrees with $\Omega_\diamond^\delta$ on the discretized rectangle and its lower side. Let $\Psi_\delta:\widetilde\Omega^\delta\to\mathbb H$ be the conformal map taking $a^\delta$ to $\infty$ and $0$ to $0$, with scale fixed by $\Psi_\delta'(0)=1$. Take the holomorphic square root $f^\delta=\sqrt{\Psi_\delta'}$ with $f^\delta(0)=1$.

There exists $\varepsilon(\delta,r,R,s,t)\to0$ as $\delta\downarrow0$ such that

$$
|F^\delta(z^\delta)-f^\delta(z^\delta)|\le \varepsilon(\delta,r,R,s,t)
$$

for rhombus centers $z^\delta$ in the connected component of the $r$-interior of $\Omega^\delta$ containing the interior neighborhood of $b^\delta$ in Figure 8B. The $r$-interior consists of points at distance at least $r$ from the boundary. The error bound is uniform in the domain and the discrete isoradial graph with those fixed parameters. The target-boundary condition and its half-plane normalization are part of the comparison; the statement does not substitute normalization at an arbitrary boundary point.

## Depends on

- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md).
- [Discrete half-plane normalizer for the spin-Ising fermion](spin-ising-discrete-half-plane-normalizer.md).
- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Proof depends on

- [Interior estimates for an s-holomorphic function from its primitive](s-holomorphic-interior-estimates-from-primitive.md).
- [Discrete half-plane normalizer for the spin-Ising fermion](spin-ising-discrete-half-plane-normalizer.md)
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Sources

- D. Chelkak and S. Smirnov, [*Universality in the 2D Ising model and conformal invariance of fermionic observables*](https://doi.org/10.1007/s00222-011-0371-2), *Invent. Math.* 189 (2012), 515–580, §5, boundary conditions (A°)–(C°), equation (5.3), Figure 8B and Theorem 5.6; read in [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2).
