# Alpha complex and alpha filtration in Euclidean space

For a finite point set $P \subset \mathbb{R}^d$ and scale $r \ge 0$, the alpha complex $\mathrm{Alpha}_r(P)$ is the nerve of the family of closed balls of radius $r$ intersected with the Voronoi cells of $P$, forming a nested filtration of subcomplexes of the ambient Čech and Delaunay complexes.

Let $P = \{p_1, \dots, p_n\} \subset \mathbb{R}^d$ be a finite nonempty point set ($d \ge 1$), and for each $p \in P$ let its closed Voronoi cell be

$$V_P(p) = \{z \in \mathbb{R}^d : \|z - p\|_2 \le \|z - q\|_2 \text{ for all } q \in P\}.$$

For every scale $r \ge 0$, define the restricted closed ball $R_r(p) = V_P(p) \cap \bar{B}_{\mathbb{R}^d}(p, r)$. The *alpha complex* at scale $r$ is the abstract simplicial complex

$$\mathrm{Alpha}_r(P) = N\bigl((R_r(p))_{p \in P}\bigr),$$

that is, a nonempty subset $\sigma \subseteq P$ is a simplex of $\mathrm{Alpha}_r(P)$ if and only if $\bigcap_{p \in \sigma} (V_P(p) \cap \bar{B}_{\mathbb{R}^d}(p, r)) \ne \emptyset$ in $\mathbb{R}^d$. Because $R_r(p) \subseteq R_{r'}(p)$ for all $0 \le r \le r'$, the family $\{\mathrm{Alpha}_r(P)\}_{r \ge 0}$ is a nested simplicial filtration satisfying $\mathrm{Alpha}_r(P) \subseteq \check{C}^{\mathrm{amb}}_r(P)$ for all $r \ge 0$. In dimension $d = 2$ for points in general position, this coincides with the planar [alpha complex](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-01/alpha-complex.md) subcomplex of the [Delaunay triangulation](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-01/delaunay-triangulation.md).

## Depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Ambient Čech complex of a point set in Euclidean space](ambient-cech-complex.md)
- [Alpha complex](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-01/alpha-complex.md)
- [Delaunay triangulation](../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/delaunay-triangulations/part-01/delaunay-triangulation.md)

## Proof depends on

- [Nerve of a family of sets](../simplicial-complexes-from-point-clouds/nerve.md)
- [Ambient Čech complex of a point set in Euclidean space](ambient-cech-complex.md)

## Sources

- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.4 (Alpha Complexes, pp. 69–71).
- U. Bauer and H. Edelsbrunner, [The Morse theory of Čech and Delaunay complexes](https://doi.org/10.1090/tran/6991), *Transactions of the American Mathematical Society* 369 (2017), 3741–3762, §2.
