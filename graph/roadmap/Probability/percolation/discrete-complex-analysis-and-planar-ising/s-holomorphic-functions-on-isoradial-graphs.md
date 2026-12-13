# Spin-holomorphic (s-holomorphic) functions on isoradial graphs

A function on the medial vertices of an isoradial graph is s-holomorphic if across every corner joining a primal vertex $v$ and a dual vertex $u$, its values share the same orthogonal projection onto the line $(i(u - v))^{-1/2}\mathbb{R}$.

Let $G$ be a $\delta$-isoradial planar graph ($\delta > 0$) with dual $G^*$ and diamond graph $\diamondsuit(G)$. Each rhombus $z_e = (v_1, u_1, v_2, u_2)$ has center (medial vertex) $m_e = \frac{1}{2}(v_1 + v_2) = \frac{1}{2}(u_1 + u_2)$, and each edge $c = (v u)$ of $\diamondsuit(G)$ joining a primal vertex $v \in V(G)$ and a dual vertex $u \in V(G^*)$ (a **corner** separating two adjacent medial vertices $m_1, m_2$) has nonzero direction vector $u - v$ of length $\delta$.

Associate to each corner $c = (v u)$ the real line $\ell(c) := (i(u - v))^{-1/2}\mathbb{R} \subset \mathbb{C}$ (well-defined independent of the choice of square-root branch), and let $\lambda(c) := \delta^{1/2}(i(u - v))^{-1/2}$ be a unit vector spanning $\ell(c)$. The orthogonal projection of $w \in \mathbb{C}$ onto $\ell(c)$ is

$$
\operatorname{Proj}_{\ell(c)}(w) := \lambda(c)\,\operatorname{Re}\bigl(\overline{\lambda(c)}\, w\bigr) = \frac{1}{2}\!\left(w - i\frac{|u - v|}{u - v}\,\overline{w}\right).
$$

A complex-valued function $F$ defined on a subset of medial vertices of $G$ is **s-holomorphic** (spin-holomorphic) across a corner $c = (v u)$ separating adjacent medial vertices $m_1, m_2$ if

$$
\operatorname{Proj}_{\ell(c)}\bigl(F(m_1)\bigr) = \operatorname{Proj}_{\ell(c)}\bigl(F(m_2)\bigr),
$$

equivalently $\operatorname{Re}[\overline{\lambda(c)}\, F(m_1)] = \operatorname{Re}[\overline{\lambda(c)}\, F(m_2)]$.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)

## Proof depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)

## Sources

- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [Annals of Mathematics](https://doi.org/10.4007/annals.2010.172.1435), Section 3.1.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Section 1.2 (Figure 1C) and Definition 3.1.
