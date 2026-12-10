# Outdegrees in Galvin's bipartite orientation

Let $M$ be a finite bipartite loopless multigraph with specified bipartition $(U,D)$ and maximum degree $\Delta$. Given any proper edge coloring $\varphi$ with colors in $\{1,\ldots,\Delta\}$, each vertex $e$ of the resulting Galvin orientation has outdegree $d^+(e)\leq \Delta-1$.

## Proof sketch

Write $i=\varphi(e)$. At the endpoint in $U$, an outgoing arc leads to a color larger than $i$, giving at most $\Delta-i$ arcs. At the endpoint in $D$, it leads to a smaller color, giving at most $i-1$. Properness allows each color at most once at a given endpoint. Summing the two bounds gives $(\Delta-i)+(i-1)=\Delta-1$.

## Depends on

- [Galvin's orientation for a bipartite multigraph](galvin-orientation.md)
- [Maximum degree of a multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/max-degree.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3, the two endpoint bounds for a bipartition.
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.1 (König's equality) and §2.1, Lemma 2.2 (outdegree bound).
