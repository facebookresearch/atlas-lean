# Alon's explicit triangle-free graphs with a spectral bound

For every positive integer $k$ not divisible by $3$, Alon constructs a finite simple triangle-free graph on $n=2^{3k}$ vertices with each vertex of degree $d=2^{k-1}(2^{k-1}-1)$. Its real adjacency matrix has entry $1$ on adjacent vertex pairs and $0$ otherwise. It has largest eigenvalue $d$, with the constant vector as an eigenvector. List the eigenvalues with multiplicity and put one occurrence of $d$ first. Every remaining eigenvalue $\mu$ satisfies

$$
-9\cdot 2^k-3\cdot 2^{k/2}-\tfrac14
\;\le\;\mu\;\le\;
4\cdot 2^k+2\cdot 2^{k/2}+\tfrac14.
$$

Here $2^{k/2}$ means $\sqrt{2^k}$. The statement includes $k=1$, when $d=0$ and the graph has no edges; it does not assert that $d$ is simple for every allowed $k$.

## Depends on

- [Finite simple graph](../../planar-graphs-and-minors/graph-minors/fin-graph.md)

## Expansion

Separate the additive Cayley graph construction on the triples over $\mathbb F_{2^k}$ from its two guarantees. In the construction, split the nonzero field elements according to the first bit of their seventh powers and form the two sets of triples $(w,w^3,w^5)$. Use the parity-check columns of the binary BCH code of designed distance $7$ to show that the connection set has the stated size and that no three distinct generators sum to zero. For the spectrum, record diagonalization by the additive characters, the resulting product of two sums in terms of the two projected Hamming weights, and the Carlitz–Uchiyama estimates used for the dual BCH codes of designed distances $7$ and $9$ in equations (1) and (2). The expansion should connect those bounds to the two spectral endpoints. It need not include the separate Lovász theta bound in part 3 of the theorem.

## Sources

- N. Alon, “Explicit Ramsey graphs and orthonormal labelings”, *Electronic Journal of Combinatorics* 1 (1994), R12, [doi:10.37236/1192](https://doi.org/10.37236/1192), §2, pp. 2–5: the construction, Theorem 2.1 parts 1–2, and their proof, including equations (1)–(2).
