# Stasheff associahedra

The Stasheff associahedron $K_n$ is a compact $(n-2)$-dimensional cell complex whose faces are indexed by planar rooted trees with $n$ leaves and whose boundary strata encode all parenthesizations of an $n$-fold product.

For every integer $n \ge 2$, the **Stasheff associahedron** $K_n$ is a contractible convex polytope (equivalently, a compact CW-complex and smooth manifold with corners) of dimension $n - 2$ characterized combinatorially as follows:

1. **Face poset:** The $k$-dimensional faces of $K_n$ ($0 \le k \le n - 2$) stand in order-reversing bijection with isomorphism classes of planar rooted trees $T$ having $n$ leaves and $n - 1 - k$ internal vertices, each of valence at least $3$ (at least two incoming edges and one outgoing edge). In particular, the vertices ($k = 0$) correspond to planar binary rooted trees with $n$ leaves, whose count is the Catalan number $C_{n-1} = \frac{1}{n}\binom{2n-2}{n-1}$, and the unique top cell ($k = n - 2$) is the $n$-corolla.

2. **Boundary facet decomposition:** For $n \ge 3$, the codimension-$1$ boundary $\partial K_n$ is the union of $\frac{n(n-1)}{2} - 1$ facets indexed by pairs $(r, s)$ with $r, s \ge 2$, $r + s = n + 1$, and insertion slot $1 \le k \le r$, each canonically homeomorphic to a product of lower associahedra:

$$
\partial K_n = \bigcup_{\substack{r, s \ge 2 \\ r + s = n + 1}} \bigcup_{k=1}^{r} \iota_{r, s; k}(K_r \times K_s).
$$

3. **Low-dimensional instances and moduli realization:** $K_2$ is a single point, $K_3$ is a closed interval $[0, 1]$, and $K_4$ is a pentagon. Under the real Deligne–Mumford compactification, $K_n$ is diffeomorphic as a manifold with corners to the compactified moduli space $\overline{\mathcal R}^{n+1}$ of disks with $n + 1$ boundary marked points modulo $\operatorname{PSL}(2, \mathbb R)$.

## Depends on

- [CW complexes](../../../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)
- [Cellular chain complex](../../../../../../Topology/algebraic-topology/homology-cohomology/cellular-homology-of-cw-complexes/cellular-chain-complex.md)

## Proof depends on

- [CW complexes](../../../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)
- [Cellular chain complex](../../../../../../Topology/algebraic-topology/homology-cohomology/cellular-homology-of-cw-complexes/cellular-chain-complex.md)

## Sources

- J. D. Stasheff, *Homotopy associativity of H-spaces. I*, Trans. Amer. Math. Soc. 108 (1963), 275–292, §2–3, [doi:10.2307/1993608](https://doi.org/10.2307/1993608).
- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, §9.2.1 (Stasheff polytopes), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, §9f (Associahedra and stable disks), [doi:10.4171/063](https://doi.org/10.4171/063).
