# Conformal invariance of the critical 2D Ising fermionic observables

Along uniformly non-degenerate isoradial approximations of a bounded simply connected Dobrushin domain $(\Omega; a, b)$, the rescaled FK-Ising fermion converges uniformly on compacts to $\sqrt{\Phi'}$ for the strip map $\Phi$, and the normalized spin-Ising fermion converges to $\sqrt{\Psi'}$ for the half-plane map $\Psi$.

Let $(\Omega; a, b)$ be a bounded simply connected planar domain with two distinct prime ends $a, b \in \partial\Omega$, and let $(\Omega_\delta; a_\delta, b_\delta)$ be discrete Dobrushin domains on $\delta$-isoradial graphs ($\delta \downarrow 0$) satisfying the uniform bounded-angles condition $\theta_e \in [\eta, \pi/2 - \eta]$ ($\eta > 0$) and converging to $(\Omega; a, b)$ in the Carathéodory sense.

1. **FK-Ising fermionic observable (Chelkak–Smirnov Theorem A / Theorem 4.3):** Let $\Phi : \Omega \to \mathbb{R} \times (0, 1)$ be a conformal bijection mapping $(a, b)$ to $(-\infty, +\infty)$ (unique up to real horizontal translation, so $\Phi'$ is uniquely determined). Then uniformly on compact subsets of $\Omega$ as $\delta \downarrow 0$,

$$
\frac{1}{\sqrt{2\delta}}\, F_{\Omega_\delta}^{\mathrm{FK}}(z) \longrightarrow \sqrt{\Phi'(z)},
$$

and the associated discrete primitive $H_\delta = \operatorname{Im}\int (F_{\Omega_\delta}^{\mathrm{FK}} / \sqrt{2\delta})^2\,dz$ (with boundary values $0$ on the free arc and $1$ on the wired arc) converges uniformly on compact subsets of $\Omega$ to the harmonic function $\operatorname{Im}\Phi(z)$.

2. **Spin-Ising fermionic observable (Chelkak–Smirnov Theorem B / Theorem 5.6):** Let $\Psi : \Omega \to \mathbb{H}$ be any conformal bijection mapping $(a, b)$ to $(\infty, 0)$ (unique up to positive real scaling, which cancels in the ratio below), and let $c \in \partial\Omega \setminus \{a, b\}$ be a boundary point where $\partial\Omega$ is smooth, approximated by boundary medial edges $c_\delta \to c$. Then uniformly on compact subsets of $\Omega$ as $\delta \downarrow 0$,

$$
\frac{F_{\Omega_\delta}^{\mathrm{spin}}(z)}{|F_{\Omega_\delta}^{\mathrm{spin}}(c_\delta)|} \longrightarrow \sqrt{\frac{\Psi'(z)}{|\Psi'(c)|}}.
$$

## Expansion

Break this scaling-limit theorem into intermediate results:

1. **Discrete Dirichlet comparison for $H_\delta$:** Construct discrete harmonic majorants and minorants for $H_\delta = \operatorname{Im}\int F_\delta^2\,dz$ using its primal subharmonicity and dual superharmonicity together with its constant Dirichlet boundary values on the two Dobrushin arcs.
2. **Uniform interior boundedness and equicontinuity:** Derive uniform $L^\infty$ bounds on $H_\delta$ and interior Lipschitz bounds on $F_\delta$ on compact subsets of $\Omega$ via Chelkak–Smirnov regularity estimates for s-holomorphic functions.
3. **Continuum Riemann–Hilbert uniqueness:** Prove that any holomorphic limit $f$ on $\Omega$ whose primitive $h = \operatorname{Im}\int f^2\,dz$ takes continuous Dirichlet boundary values $0$ and $1$ on the two arcs (bounded on $\Omega$) satisfies $f^2 = \Phi'$, and analogously identify $\Psi'$ for the spin-Ising boundary problem.
4. **Carathéodory stability and boundary-point normalization:** Control the boundary growth near $a_\delta$ and $b_\delta$ uniformly under Carathéodory convergence to pass to the strip and half-plane normalizations.

## Depends on

- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Discrete primitive $\operatorname{Im}\int F^2\,dz$ of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Proof depends on

- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Discrete primitive $\operatorname{Im}\int F^2\,dz$ of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Sources

- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [Annals of Mathematics](https://doi.org/10.4007/annals.2010.172.1435), Theorem 2.2.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Theorem A (Theorem 4.3) and Theorem B (Theorem 5.6).
