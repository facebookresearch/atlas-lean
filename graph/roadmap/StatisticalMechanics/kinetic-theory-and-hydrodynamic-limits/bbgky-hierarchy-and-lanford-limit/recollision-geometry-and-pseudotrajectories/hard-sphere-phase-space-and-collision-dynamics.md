# Hard-sphere phase space, collision law and pathological trajectories

The configurations of $N$ hard spheres of diameter $\varepsilon$ form an excluded-volume phase space on which the spheres move freely and reflect elastically at contact, and a trajectory is pathological when this rule breaks down.

Let $d \ge 2$, $N \ge 1$ and $\varepsilon > 0$. The *hard-sphere phase space* is

$$
\mathcal{D}_N^\varepsilon = \big\{ Z_N = (x_1, \dots, x_N, v_1, \dots, v_N) \in (\mathbb{R}^d)^N \times (\mathbb{R}^d)^N : |x_i - x_j| > \varepsilon \text{ for all } i \neq j \big\}.
$$

The *hard-sphere dynamics* moves the spheres freely, $\dot{x}_i = v_i$ and $\dot{v}_i = 0$, between contacts. At a contact $|x_i - x_j| = \varepsilon$ of exactly two spheres with $\nu_{ij} = (x_i - x_j)/\varepsilon$ and $\nu_{ij} \cdot (v_i - v_j) < 0$, the velocities $v_i$ and $v_j$ are replaced by

$$
v'_i = v_i - \big(\nu_{ij} \cdot (v_i - v_j)\big)\, \nu_{ij},
\qquad
v'_j = v_j + \big(\nu_{ij} \cdot (v_i - v_j)\big)\, \nu_{ij}.
$$

The *trajectory* of an initial configuration $Z_N \in \mathcal{D}_N^\varepsilon$ is the motion for $t \ge 0$ that these rules generate. It is *pathological* if it reaches a contact in which more than two spheres touch, or a *grazing* contact, one with $\nu_{ij} \cdot (v_i - v_j) = 0$, or has infinitely many collisions in some bounded time interval.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, Zurich Lectures in Advanced Mathematics, EMS, 2013, [doi:10.4171/129](https://doi.org/10.4171/129) (not read; unverified); read in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>, whose numbering is used here: Section 4.1, the dynamics (4.1.1)–(4.1.2) and the definition of a pathological trajectory before Proposition 4.1.1.
