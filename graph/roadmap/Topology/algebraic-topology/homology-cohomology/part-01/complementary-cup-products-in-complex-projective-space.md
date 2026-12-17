# Cup products of generators in complementary degrees of complex projective space

Let $n\ge 2$ and let $i,j\ge 1$ be integers with $i+j=n$; cohomology has integer coefficients. If $a$ generates $H^{2i}(\mathbb{CP}^n)$ and $b$ generates $H^{2j}(\mathbb{CP}^n)$, then the [cup product](../cup-product.md) $a\smile b$ generates $H^{2n}(\mathbb{CP}^n)$.

## Depends on

- [The cup product](../cup-product.md)

## Proof depends on

- [The cell structure of complex projective space](complex-projective-space-cell-structure.md), for the cells and skeleta used in the cohomology computations.
- [The complement of a coordinate subspace of complex projective space deformation retracts onto the complementary subspace](complex-projective-complement-deformation-retraction.md), for the comparisons of pairs.
- [The cohomology long exact sequence of a pair](../cohomology-long-exact-sequence-pair.md), for the comparisons of pairs.
- [Relative singular cohomology](../relative-cohomology.md), for the relative classes.
- [Small singular chains for a cover](../small-singular-chains.md), for excision on relative cochains in the affine chart and for the relative cup product.
- [Local cross products of integral cohomology generators](../local-cohomology-product-of-generators.md), for the product in the affine chart.

## Expansion

- Define $\mathbb{CP}^i\subset\mathbb{CP}^n$ as the subspace where $x_{i+1}=\dots=x_n=0$ and $\mathbb{CP}^j\subset\mathbb{CP}^n$ as the subspace where $x_0=\dots=x_{i-1}=0$, which meet in the single point $p$ whose only nonzero coordinate is $x_i$, and define $U$ as the open subset where $x_i\neq 0$, identified with $\mathbb C^i\times\mathbb C^j$ by setting $x_i=1$, so that $p$ is the origin and $\mathbb{CP}^i\cap U$ and $\mathbb{CP}^j\cap U$ are the two coordinate factors (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).
- Prove that the map $H^{2n}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\{p\})\to H^{2n}(\mathbb{CP}^n)$ is an isomorphism, using a deformation retraction of $\mathbb{CP}^n\setminus\{p\}$ onto a copy of $\mathbb{CP}^{n-1}$, the long exact sequences of the two pairs with the five lemma, and $H^{2n}(\mathbb{CP}^n,\mathbb{CP}^{n-1})\cong H^{2n}(\mathbb{CP}^n)$ from the cell structure (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).
- Prove that restriction to $U$ is an isomorphism $H^{2n}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\{p\})\to H^{2n}(U,U\setminus\{p\})$ by excision (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).
- Prove that the map $H^{2i}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\mathbb{CP}^j)\to H^{2i}(\mathbb{CP}^n)$ and the restriction $H^{2i}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\mathbb{CP}^j)\to H^{2i}(U,U\setminus\mathbb{CP}^j)$ are isomorphisms, by comparing them with the pair $(\mathbb{CP}^i,\mathbb{CP}^i\setminus\{p\})$: restriction $H^{2i}(\mathbb{CP}^n)\to H^{2i}(\mathbb{CP}^i)$ is an isomorphism from the cell structure, $\mathbb{CP}^i\setminus\{p\}$ deformation retracts onto $\mathbb{CP}^{i-1}$, excision applies in the chart, and $\mathbb{CP}^n\setminus\mathbb{CP}^j$ deformation retracts onto $\mathbb{CP}^{i-1}$; the same holds with $i$ and $j$ interchanged (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).
- Prove that the relative cup product $H^{2i}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\mathbb{CP}^j)\times H^{2j}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\mathbb{CP}^i)\to H^{2n}(\mathbb{CP}^n,\mathbb{CP}^n\setminus\{p\})$, whose two relative subspaces are open with union $\mathbb{CP}^n\setminus\{p\}$, corresponds under restriction to $U$ to the local cross product, and conclude by naturality of the cup product that $a\smile b$ is a generator (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).

A good expansion also links pages, which these steps use, for homotopy invariance of singular cohomology (a deformation retraction induces isomorphisms on cohomology of spaces and pairs), for the five lemma for abelian groups, and for cellular cohomology (Hatcher, 2015, §3.1, Theorem 3.5, p. 203).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, 2015 reprinting, authors' online copy <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618), read: §3.2, “Spaces with Polynomial Cohomology,” Theorem 3.19 and its proof, pp. 220–221, written for real projective space with the statement on p. 221 that complex projective spaces are handled by the same argument with $\mathbb Z$ coefficients, each $H^k$ replaced by $H^{2k}$ and $\mathbb R$ by $\mathbb C$; §3.1, Theorem 3.5, p. 203.
