# A fixed-point-free homeomorphism with Lefschetz number one

Let $C_a$ be the circle of radius $a$ centred at the origin in $\mathbb C$. Consider the subspace

$$
Y=C_1\cup\{(2+\tanh u)e^{iu}:u\in\mathbb R\}\cup C_3.
$$

There is a self-homeomorphism of $Y$ which moves parameter $u$ to $u+1$ on the spiral and multiplies each point of the two circles by $e^{i}$, a rotation through one radian. This map has no fixed point but is homotopic to the identity. The space is compact; its three path components are the two circles and the spiral, which is homeomorphic to a line.

Since this map is homotopic to the identity, its Lefschetz number $\tau$ equals that of the identity, which is $1$ because the three path components of $Y$ are two circles and a line. Thus compactness alone does not give the fixed-point conclusion of the [finite-complex theorem](README.md).

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Path component](../../../general-topology/path-component.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Homotopy of continuous maps](../../homotopy-theory/homotopy.md)
- [Singular homology functor](../../homology-cohomology/singular-homology-theory/singular-homology-functor.md)

## Proof depends on

- [Singular chain complex](../../homology-cohomology/singular-homology-theory/singular-chain-complex-functor.md)
- [Cellular chains compute singular homology](../../homology-cohomology/cellular-homology-of-cw-complexes/cellular-homology.md)
- [Homotopic maps induce the same maps on singular homology](../../homology-cohomology/singular-homology-theory/singular-homology/homology-homotopy-invariance.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), ENS 2009–10, E.85(3), p. 178, and [solution, p. 193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193) (the parametrised example and the map).
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188), §2.C, printed p. 179, example following Theorem 2C.3 (the space, the fixed-point-free homeomorphism homotopic to the identity, its three path components and its Lefschetz number).
