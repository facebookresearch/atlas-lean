# A fixed-point-free homeomorphism with Lefschetz number one

Let $C_a$ be the circle of radius $a$ centred at the origin in $\mathbb C$. Consider the subspace

$$
Y=C_1\cup\{(2+\tanh u)e^{iu}:u\in\mathbb R\}\cup C_3.
$$

There is a self-homeomorphism of $Y$ which moves parameter $u$ to $u+1$ on the spiral and rotates each circle through one radian. This map has no fixed point but is homotopic to the identity. The space is compact and connected; its three path components are the two circles and the spiral, which is homeomorphic to a line.

For ordinary real singular homology, $H_0(Y;\mathbb R)\cong\mathbb R^3$, $H_1(Y;\mathbb R)\cong\mathbb R^2$ and the higher groups are zero. The induced maps are identities, and the Lefschetz number is $1$. Thus compactness alone does not give the fixed-point conclusion of the [finite-complex theorem](README.md).

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Connected space](../../../general-topology/connectedness/connected-space.md)
- [Path component](../../../general-topology/path-component.md)
- [Homeomorphism](../../../topological-spaces/homeomorphism.md)
- [Homotopy of continuous maps](../../homotopy-theory/homotopy.md)
- [Singular homology functor](../../homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Singular chain complex](../../homology-cohomology/singular-chain-complex-functor.md)
- [Cellular chains compute singular homology](../../homology-cohomology/cellular-homology.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), ENS 2009–10, E.85(3), p. 178, and [solution, p. 193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193) (the parametrised example, the map and its real homology).
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188), §2.C, printed p. 179, example following Theorem 2C.3 (the homotopy-to-the-identity description for the double-limit spiral).
