# Local cross products of integral cohomology generators

Write $P_d=(\mathbb R^d,\mathbb R^d\setminus\{0\})$ for $d>0$.
For $a,b>0$, the relative cohomology cross product is the map

$$
H^a(P_a;\mathbb Z)\otimes H^b(P_b;\mathbb Z)
\longrightarrow H^{a+b}(P_{a+b};\mathbb Z)
$$

obtained by pulling the two classes back along the coordinate
projections and cupping with their respective supports. The union
of the two relative subspaces is the complement of $(0,0)$.
The groups on either side are infinite cyclic, and the cross product
of two generators is a generator.

## Depends on

- [Relative singular cohomology](relative-cohomology.md): the factors and the target are cohomology groups of pairs.
- [The cup product](cup-product.md): the exterior product uses the cup product of the two projection pullbacks.

## Proof depends on

- [Small singular chains for a cover](small-singular-chains.md): use excision for the relative cochains and the open sets specifying their supports.
- [The cohomology long exact sequence of a pair](cohomology-long-exact-sequence-pair.md): the groups of the punctured pairs reduce to the cohomology of spheres.
- [The Eilenberg–Zilber theorem](eilenberg-zilber-theorem.md): the relative cross product is induced by the chain comparison for products.
- [Relative cohomology Künneth isomorphism for CW pairs](part-01/relative-cohomology-kunneth-cw-pairs.md)
- [Cross products of mod-two cubical cohomology generators](part-01/cubical-cohomology-generator-cross-product.md)

## Expansion

- Define, for open subsets $A,B$ of a space $X$, the relative [cup product](cup-product.md) $H^k(X,A;R)\times H^\ell(X,B;R)\to H^{k+\ell}(X,A\cup B;R)$ as the map induced by the cup product of a cochain vanishing on chains in $A$ with one vanishing on chains in $B$, through the cochains vanishing on sums of chains in $A$ and chains in $B$ (Hatcher, 2002, Section 3.2, p. 209).
- Prove that for open $A,B\subseteq X$ the cochains vanishing on sums of chains in $A$ and chains in $B$ compute $H^\ast(X,A\cup B;R)$, using [small singular chains](small-singular-chains.md) (Hatcher, 2002, Section 3.2, pp. 209–210).
- Prove that excision and radial retraction identify $H^d(P_d;\mathbb Z)$ with $H^d(I^d,\partial I^d;\mathbb Z)$ for $d>0$ (not covered in Hatcher, 2002, Section 3.2).
- Prove that $H^*(I^d,\partial I^d;\mathbb Z)$ is concentrated in degree $d$, where it is free of rank one, for $d>0$ (not covered in Hatcher, 2002, Section 3.2).
- Prove that the [relative Künneth isomorphism](part-01/relative-cohomology-kunneth-cw-pairs.md) applied to the two finite cubical CW pairs with integral coefficients sends the tensor of two top-degree generators to a generator (not covered in Hatcher, 2002, Section 3.2).
- Prove that the boundary-collapse [quotient maps](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md) $I^a\to S^a$ and $I^b\to S^b$ identify the cross product in the [mod-two cubical generator calculation](part-01/cubical-cohomology-generator-cross-product.md) with $H^a(S^a;\mathbb Z/2\mathbb Z)\times H^b(S^b;\mathbb Z/2\mathbb Z)\to H^{a+b}(S^a\times S^b;\mathbb Z/2\mathbb Z)$ (Hatcher, 2002, Section 3.2, proof of Theorem 3.19).
- Prove that the punctured-pair-to-cube comparison commutes with coordinate-projection pullbacks and the [relative cup product](cup-product.md) (not covered in Hatcher, 2002, Section 3.2).

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, 2015 reprinting, §3.2, “A Künneth Formula,” Theorem 3.18, and the proof of Theorem 3.19, which uses this cross product for cubes.
