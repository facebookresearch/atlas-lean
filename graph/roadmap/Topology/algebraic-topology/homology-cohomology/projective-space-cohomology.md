# The integral cohomology ring of finite complex projective space

For each $n\geq 0$, the graded integral cohomology ring of $\mathbb{CP}^n$
is

$$
H^*(\mathbb{CP}^n;\mathbb Z)\cong\mathbb Z[x]/(x^{n+1}),\qquad |x|=2.
$$

For $n\geq 1$, normalize $x$ so that it evaluates to $1$ on the
complex-oriented projective line $\mathbb{CP}^1\subset\mathbb{CP}^n$.
For $n=0$ the quotient sets $x=0$. The usual linear inclusion of
projective spaces pulls back the normalized generator to the normalized
generator (or to zero when the smaller space is a point).

## Depends on

- [The cup product](cup-product.md)

## Proof depends on

- [Cellular homology](cellular-homology.md)
- [The cohomology long exact sequence of a pair](cohomology-long-exact-sequence-pair.md), to pass between classes with support and absolute classes.
- [Small singular chains for a cover](small-singular-chains.md), for excision on relative cochains in a coordinate chart.
- [Local cross products of integral cohomology generators](local-cohomology-product-of-generators.md), for the product in the coordinate chart.
- [The cell structure of complex projective space](part-01/complex-projective-space-cell-structure.md), for the cellular cohomology of $\mathbb{CP}^n$.
- [Cup products of generators in complementary degrees of complex projective space](part-01/complementary-cup-products-in-complex-projective-space.md), for the product in degree $2n$.
- [The complement of a coordinate subspace of complex projective space deformation retracts onto the complementary subspace](part-01/complex-projective-complement-deformation-retraction.md), for the comparisons of pairs.

## Expansion

- Prove that $H^k(\mathbb{CP}^n;\mathbb Z)$ is infinite cyclic for even $k$ with $0\le k\le 2n$ and zero for every other $k$: with the [cell structure](part-01/complex-projective-space-cell-structure.md), the cellular cochain complex has one copy of $\mathbb Z$ in each even degree up to $2n$, no other terms, and zero coboundaries (Hatcher, 2015, §3.1, Theorem 3.5, p. 203, applied to the cell structure of Chapter 0, Example 0.6, pp. 6–7).
- Prove that for $1\le m\le n$ restriction to the linear subspace $\mathbb{CP}^m$ is an isomorphism on $H^k(-;\mathbb Z)$ for every $k\le 2m$ (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).
- Prove by induction on $n$ that if $x$ generates $H^2(\mathbb{CP}^n;\mathbb Z)$, then $x^k$ generates $H^{2k}(\mathbb{CP}^n;\mathbb Z)$ for $0\le k\le n$: for $k<n$ restrict to $\mathbb{CP}^{n-1}$, and for $k=n$ apply the [complementary cup product result](part-01/complementary-cup-products-in-complex-projective-space.md) with $i=1$ (stated without proof in Hatcher, 2015, §3.2, proof of Theorem 3.19, pp. 220–221).

A good expansion also adds a page for cellular cohomology (Hatcher, 2015, §3.1, Theorem 3.5, p. 203), which the first step uses.

Neither these steps nor the pages listed above cover two clauses of the statement: the normalization of $x$ by its value on the complex-oriented projective line, and the pullback of the normalized generator along the linear inclusion of a smaller projective space. A good expansion also adds steps or pages for them.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, 2015 reprinting, §3.2, “Spaces with Polynomial Cohomology,” Theorem 3.19 (originally numbered Theorem 3.12).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, 2015 reprinting, authors' online copy <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618), read: Chapter 0, Example 0.6, pp. 6–7; §3.1, Theorem 3.5, p. 203; §3.2, Theorem 3.19 and its proof, pp. 220–221.
