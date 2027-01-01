# Reversing a summand of a connected sum does not change the Lee complex

Let $p=(0,1,0)$ and $q=(0,-1,0)$, and let $T_1\subset\{x\le0\}$ and $T_2\subset\{x\ge0\}$ be smooth arcs in $\mathbb R^3$ as in the definition of the [connected sum](../knots-links-and-ambient-isotopy/connected-sum-of-oriented-knots.md): each meets the plane $x=0$ only in its endpoints $p$ and $q$ and is parallel to the $x$-axis near them. Let $\rho(x,y,z)=(x,-y,-z)$ be the half-turn about the $x$-axis. Then $\rho(T_2)$ is an arc of the same kind as $T_2$. Suppose that the projection of the knot $T_1\cup T_2$ to the $xy$-plane is a knot diagram $D$. Then the projection of $T_1\cup\rho(T_2)$ is a knot diagram $D'$, and there is an isomorphism of cochain complexes

$$
C_{\mathrm{Lee}}(D)\cong C_{\mathrm{Lee}}(D')
$$

that preserves the homological and the quantum gradings. In particular $H_{\mathrm{Lee}}(T_1\cup T_2)\cong H_{\mathrm{Lee}}(T_1\cup\rho(T_2))$ as filtered vector spaces.

If $T_1\cup T_2$ is the connected sum $K_1\mathbin{\#}K_2$ of oriented knots, then $T_1\cup\rho(T_2)$, with the orientation of $T_1$, is $K_1\mathbin{\#}K_2^r$, where $K_2^r$ is $K_2$ with the reversed orientation.

## Depends on

- [Connected sum of oriented knots](../knots-links-and-ambient-isotopy/connected-sum-of-oriented-knots.md)
- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)

## Proof depends on

- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)
- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md)
- [Cube of resolutions and merge/split edge maps](../khovanov-homology/cube-of-resolutions-and-edge-maps.md)
- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md), for the two gradings

## Expansion

The proof compares the two cubes of resolutions state by state: the half-turn reflects the projection of $T_2$ and exchanges over and under, so it keeps the two smoothings of every crossing, and in every state the arc through $T_2$ closes the same circle with the arc through $T_1$. The same argument applies to the Khovanov complex. An expansion compares the statement with the known results on mutation of knots.

## Sources

- J. Rasmussen, [*Khovanov homology and the slice genus*](https://doi.org/10.1007/s00222-010-0275-6), Invent. Math. 182 (2010), 419–447, §3.1, for the connected sum sequence to which this page is applied.

The statement and its proof are derived here.
