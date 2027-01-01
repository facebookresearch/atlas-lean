# S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables

At the critical isoradial weights $x_e = \tan(\theta_e/2)$, both the FK-Ising and spin-Ising fermionic observables are s-holomorphic across every interior corner and satisfy homogeneous discrete Riemann–Hilbert boundary conditions along $\partial\Omega_\delta$.

Let $(\Omega_\delta; a_\delta, b_\delta)$ be a finite simply connected discrete Dobrushin domain of a $\delta$-isoradial graph $G$ equipped with critical weights $x_e = \tan(\theta_e/2)$, and let $F$ denote either the FK-Ising observable $F_{\Omega_\delta}^{\mathrm{FK}}$ or the spin-Ising observable $F_{\Omega_\delta}^{\mathrm{spin}}$ (multiplied by the global phase fixing its value at $a_\delta$).

1. **Interior s-holomorphicity:** Across every interior corner $c = (v u)$ of $\Omega_\delta$ ($v \in V(G)$, $u \in V(G^*)$) separating adjacent medial vertices $m_1$ and $m_2$, the observable $F$ satisfies the s-holomorphicity identity with corner line $\ell(c) = (i(u - v))^{-1/2}\mathbb{R}$:

$$
\operatorname{Proj}_{\ell(c)}\bigl(F(m_1)\bigr) = \operatorname{Proj}_{\ell(c)}\bigl(F(m_2)\bigr).
$$

2. **Discrete Riemann–Hilbert boundary condition:** Along every boundary medial edge $z \in \partial\Omega_\delta \setminus \{a_\delta, b_\delta\}$ with counterclockwise unit boundary tangent $\tau(z) = i\nu_{\mathrm{out}}(z)$ (where $\nu_{\mathrm{out}}(z)$ is the outward unit normal), the complex argument of $F(z)$ is fixed modulo $\pi$: for the FK-Ising observable $F_{\Omega_\delta}^{\mathrm{FK}}$,

$$
F_{\Omega_\delta}^{\mathrm{FK}}(z) \in \bigl(\tau(z)\bigr)^{-1/2}\,\mathbb{R} \quad \text{on the free arc } \partial_{a_\delta b_\delta}, \qquad F_{\Omega_\delta}^{\mathrm{FK}}(z) \in i\,\bigl(\tau(z)\bigr)^{-1/2}\,\mathbb{R} \quad \text{on the wired arc } \partial_{b_\delta a_\delta},
$$

whereas for the spin-Ising observable $F_{\Omega_\delta}^{\mathrm{spin}}$ the same line $\bigl(\tau(z)\bigr)^{-1/2}\,\mathbb{R}$ applies on both arcs, the $-$ arc $\partial_{a_\delta b_\delta}$ and the $+$ arc $\partial_{b_\delta a_\delta}$. Consequently $F(z)^2 \tau(z) \in \mathbb{R}$ on both arcs away from $a_\delta, b_\delta$, so the discrete primitive $H = \operatorname{Im}\int F^2\,dz$ is constant along each boundary arc (taking boundary values $0$ on the free arc and $1$ on the wired arc for $F_{\Omega_\delta}^{\mathrm{FK}}/\sqrt{2\delta}$).

## Depends on

- [Smirnov's fermionic Ising observables on critical isoradial domains](smirnov-fermionic-ising-observable.md)
- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Discrete primitive $\operatorname{Im}\int F^2\,dz$ of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)

## Proof depends on

- [Smirnov's fermionic Ising observables on critical isoradial domains](smirnov-fermionic-ising-observable.md)
- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Discrete primitive $\operatorname{Im}\int F^2\,dz$ of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)

## Sources

- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [Annals of Mathematics](https://doi.org/10.4007/annals.2010.172.1435), Theorem 4.3 and Lemma 4.5.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Proposition 2.2, Proposition 2.5, and Section 3.6.
