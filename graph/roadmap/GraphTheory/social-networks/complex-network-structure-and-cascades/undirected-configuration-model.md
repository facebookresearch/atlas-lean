# Undirected configuration model

Given $n \ge 1$ vertices and nonnegative integer degrees $\mathbf{d} = (d_1, \dots, d_n)$ with even total degree $L_n = \sum_{i=1}^n d_i = 2m$, the **undirected configuration model** $\mathrm{CM}_n(\mathbf{d})$ is the random multigraph obtained by attaching $d_i$ labeled half-edges to vertex $i$ and choosing a uniformly random perfect matching of all $2m$ half-edges.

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

- B. Bollobás, ["A probabilistic proof of an asymptotic formula for the number of labelled regular graphs"](https://doi.org/10.1016/S0195-6698(80)80030-8), *European Journal of Combinatorics* 1 (1980), no. 4, 311–316.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 7, Section 7.2 and Proposition 7.15. Section 7.2 describes the uniform pairing of labelled half-edges and the resulting multigraph; vertices of degree zero, set aside there, are allowed here.
- M. E. J. Newman, [*Networks*](https://doi.org/10.1093/oso/9780198805090.001.0001), 2nd ed., Oxford University Press, 2018, Section 12.2.
- S. Janson, *The probability that a random multigraph is simple*, [§§1–2, pp. 1 and 5](https://arxiv.org/pdf/math/0609802v1#page=5), for the uniform partition of labelled half-edges into pairs.
