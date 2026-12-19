# Condition G2 for critical square-lattice FK-Ising interfaces

Take the square lattice with its planar dual, and replace the degree-four vertices of the medial lattice by small squares to separate the two possible passages. A Dobrushin domain is bounded by two simple paths on this modified medial lattice. The paths share their first and last directed edges, each of which lies between a primal octagon and a dual octagon. They may have longer common initial and terminal portions and are otherwise disjoint. Each boundary path separates primal from dual faces, allowing the inserted squares on either side away from the shared first and last edges. The domain is the unique bounded component cut out by the two paths that has their common endpoints $a,b$ on its boundary.

Put the critical random-cluster law with $q=2$ and $p=p_{sd}(2)=\sqrt2/(1+\sqrt2)$, the self-dual point, on the primal edges, holding the wired edges along the counterclockwise arc from $b$ to $a$ open and leaving the other arc free. The boundary-wiring graph connects the vertices along that wired arc. Explore from $a$ to $b$ on the modified medial lattice between the wired primal cluster and the dual cluster on the opposite arc. For all such admissible domains and marked points, the family of exploration laws satisfies Condition G2 with a uniform constant. Here edge configurations are weighted by $(p/(1-p))^{o}2^k$, where $o$ is the number of open edges and $k$ is the number of clusters counted after the wired arc is identified.

## Depends on

- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)
- [Random-cluster probability with a boundary wiring](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/bc-prob.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Dual square lattice](../../../GraphTheory/planar-graphs-and-minors/self-duality-of-the-square-lattice/dual-lattice.md)
- [Self-dual point $p_{sd}(q) = \sqrt q/(1 + \sqrt q)$](../../../StatisticalMechanics/random-cluster-model/critical-point-of-the-random-cluster-model/the-self-dual-point-of-the-planar-random-cluster/self-dual-point.md)

## Proof depends on

- [Four-point crossing probability for critical isoradial FK-Ising](critical-isoradial-fk-ising-four-point-crossing.md)
- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)

## Expansion

Separate the spatial Markov property for the explored admissible domains, the regular quadrilateral crossing estimates (Proposition 4.5 and Corollary 4.6), and the annulus-to-quadrilateral comparison in the proof of Proposition 4.3.

## Sources

- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), §4.1.1, pp. 41–42, (75)–(77) (fixed open edges and wired cluster weights); §4.1.3, p. 43, and Figure 9 (admissible endpoint edges and marks); §4.1.5, pp. 44–46, (79)–(81) (wired arc, exploration, and critical parameter); §4.1.6, pp. 46–51, Proposition 4.3, Remark 4.4, and the quadrilateral-crossing input in Proposition 4.5.
