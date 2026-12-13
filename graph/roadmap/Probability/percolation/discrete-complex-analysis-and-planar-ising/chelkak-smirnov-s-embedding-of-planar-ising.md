# Chelkak s-embedding and origami map of a planar Ising graph

An s-embedding maps the primal and dual vertices of a weighted planar Ising graph into the complex plane via a global solution of the Kadanoff–Ceva fermionic propagation equation, paired with a real-valued origami map.

Let $(G, x)$ be a finite or infinite planar graph equipped with positive Ising edge weights $x_e = e^{-2\beta J_e} = \tan(\theta_e/2) \in (0, 1)$ ($\theta_e \in (0, \pi/2)$), dual graph $G^*$, and combinatorial quad-graph $\diamondsuit(G)$ whose faces are quads $z_e = (v_0, u_0, v_1, u_1)$ with $v_0, v_1 \in V(G)$ and $u_0, u_1 \in V(G^*)$. Let $\mathcal{C}(G)$ denote the double cover of corners $c = (v u)$ ($v \in V(G)$, $u \in V(G^*)$) branching around every vertex and face.

1. **Kadanoff–Ceva propagation equation:** A complex-valued spinor $\mathcal{X}$ on $\mathcal{C}(G)$ (changing sign across the two sheets of the double cover) satisfies the **three-term Kadanoff–Ceva propagation equation** around every quad $z_e = (v_0, u_0, v_1, u_1)$ with corners $c_{jk} = (v_j u_k)$ if, for consistent local sheet signs around $z_e$,

$$
\mathcal{X}(c_{01}) = \mathcal{X}(c_{00})\cos\theta_e + \mathcal{X}(c_{11})\sin\theta_e,
$$

and symmetrically around the other three corners of $z_e$.

2. **S-embedding and origami map:** Given a non-vanishing solution $\mathcal{X}$ of the Kadanoff–Ceva propagation equation, the associated **s-embedding** $\mathcal{S} = \mathcal{S}_{\mathcal{X}} : V(G) \sqcup V(G^*) \to \mathbb{C}$ and **origami map** $\mathcal{Q} = \mathcal{Q}_{\mathcal{X}} : V(G) \sqcup V(G^*) \to \mathbb{R}$ are defined up to additive constants by requiring that across every corner $c = (v u)$ ($v \in V(G)$, $u \in V(G^*)$),

$$
\mathcal{S}(v) - \mathcal{S}(u) = \bigl(\mathcal{X}(c)\bigr)^2, \qquad \mathcal{Q}(v) - \mathcal{Q}(u) = \bigl|\mathcal{X}(c)\bigr|^2.
$$

The s-embedding $\mathcal{S}$ is called **proper** if the images of all quads $z_e$ are non-degenerate convex quadrilaterals with pairwise disjoint interiors.

## Remarks

As shown in Chelkak (ICM 2018, Section 6) and Melotti–Ramassamy–Thévenin (2024, Section 2), every quad image $\mathcal{S}(z_e)$ of a proper s-embedding is a tangential quadrilateral whose interior angles $2\phi_{v_0}, 2\phi_{u_0}, 2\phi_{v_1}, 2\phi_{u_1} \in (0, \pi)$ recover the Ising weight via $\tan\theta_e = \sqrt{\sin\phi_{v_0}\sin\phi_{v_1}/(\sin\phi_{u_0}\sin\phi_{u_1})}$ and $x_e = \tan(\theta_e/2)$, reducing on an isoradial rhombus (where $\phi_{v_0} = \phi_{v_1} = \theta_e$ and $\phi_{u_0} = \phi_{u_1} = \pi/2 - \theta_e$) to a constant origami map on $V(G)$ and on $V(G^*)$.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)

## Proof depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md)

## Sources

- D. Chelkak, *Planar Ising model at criticality: state-of-the-art and perspectives*, in *Proceedings of the International Congress of Mathematicians (ICM 2018)*, Vol. IV, World Scientific (2018), 2801–2828, [World Scientific](https://doi.org/10.1142/9789813272880_0161), Section 6.
- P. Melotti, S. Ramassamy, and P. Thévenin, *Cube moves for s-embeddings and $\alpha$-realizations*, Ann. Inst. Henri Poincaré Comb. Phys. Interact. 11 (2024), 781–843, [EMS Press](https://doi.org/10.4171/AIHPD/163), Section 2.
