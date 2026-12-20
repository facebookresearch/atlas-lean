# Common annihilators lie in every separating vertex cut

Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$ and $\mathfrak m^2\ne0$. The set $A_R=\operatorname{ann}(\mathfrak m)\setminus\{0\}$ is nonempty. Every one of its elements is a vertex adjacent to every other vertex of $\Gamma_R$. Consequently a set whose deletion leaves two vertices with no path between them must contain **all** of $A_R$.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The annihilator count for a finite local ring](common-annihilator.md)
- [The zero-divisor graph](../zero-divisor-graph.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Vertex cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)
- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md), applied to a singleton whose vertex is adjacent to all others.

## Proof depends on

- [The Jacobson radical of an Artinian ring is nilpotent](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Vertices are the nonzero zero divisors](../exists-vertex-iff.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Vertex cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)

## Expansion

Use the nonzero penultimate power of the maximal ideal to produce a common annihilator. In this finite local ring the nonzero zero divisors are exactly the nonzero nonunits in the maximal ideal. If a common annihilator survives, every other surviving vertex is joined to it.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, pp. 417–418, the local assumptions and the argument preceding (1); dominant vertices are used again before Proposition 3.4.
