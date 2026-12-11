# Discrete primitive $\operatorname{Im}\int F^2\,dz$ of an s-holomorphic function

Every s-holomorphic function $F$ on a simply connected isoradial domain admits a single-valued real discrete integral $H = \operatorname{Im}\int F^2\,dz$ on $V(G) \sqcup V(G^*)$ with corner jumps $2\delta\,|\operatorname{Proj}_{\ell(c)}(F)|^2$ that is discrete subharmonic on $G$ and discrete superharmonic on $G^*$.

Let $\Omega_\delta$ be a finite simply connected domain of a $\delta$-isoradial graph $G$ ($\delta > 0$), and let $F$ be an s-holomorphic function on the medial vertices of $\Omega_\delta$ with corner lines $\ell(c) = (i(u - v))^{-1/2}\mathbb{R}$ for corners $c = (v u)$ ($v \in V(G)$, $u \in V(G^*)$).

1. **Well-defined discrete primitive:** There exists a real-valued function $H : V(G \cap \Omega_\delta) \sqcup V(G^* \cap \Omega_\delta) \to \mathbb{R}$, unique up to an additive constant, whose increment across every corner $c = (v u)$ adjacent to a medial vertex $m$ satisfies

$$
H(v) - H(u) = 2\delta\,\bigl|\operatorname{Proj}_{\ell(c)}\bigl(F(m)\bigr)\bigr|^2 = \delta\,|F(m)|^2 - \operatorname{Im}\!\bigl(F(m)^2 (u - v)\bigr) \ge 0.
$$

Across the primal and dual diagonals of every rhombus $z_e = (v_1, u_1, v_2, u_2)$ with center $m_e$, taking differences of adjacent corner jumps yields

$$
H(v_2) - H(v_1) = \operatorname{Im}\!\bigl(F(m_e)^2 (v_2 - v_1)\bigr), \qquad H(u_2) - H(u_1) = \operatorname{Im}\!\bigl(F(m_e)^2 (u_2 - u_1)\bigr).
$$

2. **Subharmonicity and superharmonicity:** At every interior primal vertex $v \in V(G)$ and interior dual vertex $u \in V(G^*)$ whose incident rhombi lie in $\Omega_\delta$,

$$
(\Delta_G H)(v) \ge 0 \qquad \text{and} \qquad (\Delta_{G^*} H)(u) \le 0.
$$

In particular, homogeneous Riemann–Hilbert boundary conditions $F(m) \in (\tau(m))^{-1/2}\mathbb{R}$ or $F(m) \in i(\tau(m))^{-1/2}\mathbb{R}$ along a boundary arc with unit tangent $\tau(m)$ make $F(m)^2 \tau(m) \in \mathbb{R}$, hence $\operatorname{Im}(F(m)^2 \tau(m)) = 0$, translating Riemann–Hilbert boundary values of $F$ into constant Dirichlet values of $H$ along each arc.

## Depends on

- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Discrete harmonic and discrete holomorphic functions on isoradial graphs](discrete-harmonic-and-holomorphic-functions-on-isoradial-graphs.md)

## Proof depends on

- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)
- [Discrete harmonic and discrete holomorphic functions on isoradial graphs](discrete-harmonic-and-holomorphic-functions-on-isoradial-graphs.md)

## Sources

- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [Annals of Mathematics](https://doi.org/10.4007/annals.2010.172.1435), Lemma 3.6 and Remark 3.7.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Proposition 3.6 and Lemma 3.8.
