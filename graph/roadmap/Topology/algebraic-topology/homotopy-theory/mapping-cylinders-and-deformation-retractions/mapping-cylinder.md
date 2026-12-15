# Mapping cylinder of a continuous map

Let $f \colon X \to Y$ be a [continuous map](../../../topological-spaces/continuous-map.md) between [topological spaces](../../../topological-spaces/topological-space.md), and let $I = [0,1]$. Equip $X \times I$ with the [product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) and $(X \times I) \sqcup Y$ with the disjoint-union topology. The *mapping cylinder* $M_f$ of $f$ is the quotient space of $(X \times I) \sqcup Y$ (equipped with the topology making the canonical projection a [quotient map](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md)) obtained by identifying $(x, 1) \in X \times I$ with $f(x) \in Y$ for every $x \in X$. When $X = \emptyset$, $M_f$ is [homeomorphic](../../../topological-spaces/homeomorphism.md) to $Y$; when $Y = \emptyset$, $X$ must also be empty and $M_f = \emptyset$.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Quotient map](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)

## Proof depends on

None.

## Expansion

- Define the unit interval $I = [0,1]$ with its standard Euclidean subspace topology (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 2).
- Define the disjoint-union topology on the disjoint union of topological spaces (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 2).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, p. 2; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch0.pdf>.
