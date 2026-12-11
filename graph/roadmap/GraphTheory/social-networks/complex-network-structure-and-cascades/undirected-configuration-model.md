# Undirected configuration model

Given `n ≥ 1` vertices and a degree sequence
`d : Fin n → ℕ` with even total degree `∑ i, d i = 2 * m`, the undirected configuration
model `CMₙ(d)` is the random multigraph obtained by attaching `d i` labeled half-edges to
vertex `i` and choosing a uniformly random perfect matching of all `2 * m` half-edges.
It is the law on multiplicity matrices (`mult`) that is the pushforward of the uniform
law `U` on perfect matchings (`Matching`): every matching has mass
`1 / Fintype.card (Matching d)`. Loops and multiple edges are allowed.

## Definition

Let $n \ge 1$ and $\mathbf{d} = (d_1, \dots, d_n) \in \mathbb{Z}_{\ge 0}^n$ satisfy $L_n = \sum_{i=1}^n d_i = 2m$ for some integer $m \ge 0$. Form the disjoint set of $2m$ labeled half-edges (stubs)

$$
H(\mathbf{d}) = \bigl\{(i, r) : 1 \le i \le n,\; 1 \le r \le d_i\bigr\}.
$$

Choose a perfect matching of these labeled half-edges uniformly at random. Its matrix entry at $(i,j)$ counts the half-edges at $i$ whose partner is at $j$. The undirected configuration model is the pushforward of the uniform matching law under this matrix-valued map.

## Expansion

Statement prerequisites:

None. The construction uses only finite sets and uniform random perfect matchings.

## Sources

- R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press, 2017, [§7.2](https://doi.org/10.1017/9781316779422), for the uniform pairing of labelled half-edges and the multigraph it defines. Vertices of degree zero, set aside there, are allowed here.
- S. Janson, *The probability that a random multigraph is simple*, [§§1–2, pp. 1 and 5](https://arxiv.org/pdf/math/0609802v1#page=5), for the uniform partition of labelled half-edges into pairs.
