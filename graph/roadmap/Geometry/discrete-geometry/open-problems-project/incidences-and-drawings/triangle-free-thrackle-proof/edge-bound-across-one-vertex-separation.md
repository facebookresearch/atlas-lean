# Edge bound across a one-vertex separation

Let $G$ be a finite simple graph on $n>3$ vertices that is not $2$-vertex-connected. Then there are proper subgraphs $G_1$ and $G_2$, each with at least two vertices, such that $G=G_1\cup G_2$ and their vertex sets meet in at most one vertex. Their edge sets are disjoint. Writing $n_i=|V(G_i)|$ and $m_i=|E(G_i)|$, one has $n_i<n$ and

$$
|E(G)|=m_1+m_2.
$$

Consequently, if $m_i\le 1.3984(n_i-1)$ for $i=1,2$, then

$$
|E(G)|\le 1.3984(n-1).
$$

## Depends on

- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), with $k=2$.

## Proof depends on

- [Characterization of 2-vertex-connected graphs](../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected-two-iff.md): a failure of connectivity, before or after deleting one vertex, supplies the two pieces.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, opening paragraph of the proof of Lemma 2, p. 162, decomposes a non-$2$-connected counterexample into $G_1$ and $G_2$ with $|V(G_1)\cap V(G_2)|<2$ and gives the displayed edge-count calculation.
