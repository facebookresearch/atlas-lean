# Discrete harmonic and discrete holomorphic functions on isoradial graphs

On an isoradial graph $G$, critical conductances $c_e = \tan\theta_e$ define the discrete Laplacian, and discrete holomorphic functions on the diamond graph satisfy the rhombus Cauchy–Riemann equation across every quad.

Let $G$ be a $\delta$-isoradial planar graph ($\delta > 0$) with dual $G^*$ and diamond graph $\diamondsuit(G)$ whose rhombi $z_e = (v_1, u_1, v_2, u_2)$ have half-angles $\theta_e \in (0, \pi/2)$, so that both diagonals $v_2 - v_1$ and $u_2 - u_1$ are nonzero.

1. **Discrete harmonic functions:** Equip each primal edge $e = (v_1 v_2) \in E(G)$ with conductance $c_e := \tan\theta_e = |u_2 - u_1|/|v_2 - v_1| > 0$ and each dual edge $e^* = (u_1 u_2) \in E(G^*)$ with conductance $c_{e^*} := \cot\theta_e = |v_2 - v_1|/|u_2 - u_1| > 0$. A function $h : V(G) \to \mathbb{R}$ (or $\mathbb{C}$) is **discrete harmonic** at an interior vertex $v \in V(G)$ if

$$
(\Delta_G h)(v) := \sum_{v' \sim v} \tan(\theta_{(vv')})\bigl(h(v') - h(v)\bigr) = 0,
$$

and analogously on $G^*$ with conductances $\cot\theta_e$.

2. **Discrete holomorphic functions:** A function $F : V(G) \sqcup V(G^*) \to \mathbb{C}$ is **discrete holomorphic** on a rhombus $z_e = (v_1, u_1, v_2, u_2)$ if its difference quotients along the two diagonals agree:

$$
\frac{F(v_2) - F(v_1)}{v_2 - v_1} = \frac{F(u_2) - F(u_1)}{u_2 - u_1},
$$

equivalently $F(v_2) - F(v_1) = \frac{v_2 - v_1}{u_2 - u_1}(F(u_2) - F(u_1))$, pairing orthogonal diagonal differences as a discrete Cauchy–Riemann system.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)

## Proof depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)

## Sources

- R. J. Duffin, *Potential theory on a rhombic lattice*, J. Combin. Theory 5 (1968), 258–272, [ScienceDirect](https://doi.org/10.1016/S0021-9800(68)80072-9), Sections 2–3.
- C. Mercat, *Discrete Riemann surfaces and the Ising model*, Comm. Math. Phys. 218 (2001), 177–216, [Springer](https://doi.org/10.1007/s002200000348), Section 2.
- D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs*, Adv. Math. 228 (2011), 1590–1630, [ScienceDirect](https://doi.org/10.1016/j.aim.2011.06.025), Section 2.2.
