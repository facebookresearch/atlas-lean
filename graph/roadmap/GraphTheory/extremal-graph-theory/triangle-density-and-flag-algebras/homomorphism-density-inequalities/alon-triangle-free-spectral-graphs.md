# Alon's triangle-free regular graphs with small nontrivial eigenvalues

There is an infinite sequence of positive integers $k$ for which there exists a finite triangle-free $d_k$-regular simple graph $G_k$ on $n_k$ vertices such that

$$
n_k=\Theta(2^{3k}),\qquad d_k=\Theta(2^{2k}),\qquad \lambda_k=\Theta(2^k).
$$

Here triangle-free means that no three vertices are pairwise adjacent, and regular means that every vertex has exactly $d_k$ neighbors. The adjacency matrix has a $1$ for each ordered adjacent pair and a $0$ otherwise. Order its eigenvalues by decreasing **absolute value**, with multiplicity: $\lambda_k$ is the second absolute value in this ordering. All constants in the three bounds are absolute, and the bounds are along the same sequence.

## Proof sketch

Alon constructs Cayley graphs on binary vectors of length $3k$ for $k$ not divisible by three. The independence of columns in a binary code's parity-check matrix rules out triangles. Characters of the underlying abelian group give the adjacency eigenvalues, which Alon bounds using weights in dual codes. Chen, Lin, Ma and Wei state the asymptotic form above as Theorem 4.9.

## Depends on

- [Regular simple graphs on a labelled vertex set](../../../random-graphs/random-regular-graphs/regular-graphs.md)
- [Edge weight of a simple graph](../../../random-graphs/graph-limits/adj-weight.md)

## Proof depends on

- [Regular Cayley graph](../../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Sources

- N. Alon, [“Explicit Ramsey graphs and orthonormal labelings”](https://web.math.princeton.edu/~nalon/PDFS/r3k1.pdf), *Electronic Journal of Combinatorics* 1 (1994), R12, §2, Theorem 2.1 (the construction, regularity, triangle-freeness and bounds on the nonprincipal eigenvalues).
- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §4.3, Theorem 4.9 (the three asymptotic estimates and the absolute-value convention).
