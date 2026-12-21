# Cut sizes and minimum degree for a zero-divisor graph

For a finite commutative ring $R$ with $1\ne0$, write $G=\Gamma_R$ for its zero-divisor graph. When $G$ has at least two vertices, use these three integers:

- $\kappa_R$ is the least number of vertices whose deletion disconnects $G$ or leaves exactly one vertex.
- $\lambda_R$ is the least number of edges whose deletion disconnects $G$, keeping all vertices.
- $\delta_R$ is the smallest degree among the vertices of $G$.

The single-remaining-vertex clause belongs to the vertex parameter. The edge parameter asks for disconnection.

## Depends on

- [The zero-divisor graph](../zero-divisor-graph.md)
- [Vertex cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)
- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md)
- [Characterization of $k$-vertex-connectivity by vertex deletion](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected-iff.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Minimum degree of a finite graph](../../../../GraphTheory/graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)

## Proof depends on

None; this is a definition.

## Expansion

Use the minima of the two finite deletion problems and of the vertex degrees. Distinguish a separating vertex set from the alternative of leaving a singleton. No values for an empty vertex set are needed.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, pp. 416–417, definitions of the three graph parameters and their notation for the ring.
