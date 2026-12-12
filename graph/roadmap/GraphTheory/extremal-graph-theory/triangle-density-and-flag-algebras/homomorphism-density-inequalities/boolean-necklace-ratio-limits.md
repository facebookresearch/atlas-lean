# Boolean graphons approximate independent necklace ratios

Let $\ell\ge 2$ and let $r_2,\ldots,r_\ell$ be positive integers. Write $N_{c,q}$ for the cycle of length $c$ with each edge enlarged to a $q$-clique using $q-2$ private vertices. There is a sequence of nonempty finite simple graphs whose step graphons $W_j$ have $t(N_{4,q},W_j)>0$ for every $2\le q\le\ell$ and satisfy, simultaneously for every such $q$,

$$
\left(\frac{t(N_{8,q},W_j)}{t(N_{4,q},W_j)^2},\ \frac{t(N_{12,q},W_j)}{t(N_{4,q},W_j)^3}\right)
\longrightarrow \left(\frac1{r_q},\frac1{r_q^2}\right).
$$

Here a step graphon divides $[0,1]$ into equal intervals indexed by vertices and gives two points weight $1$ exactly when their vertices are adjacent, and $0$ otherwise. The claim is about a limit of tuples for single graphons, not exact attainment of each tuple.

## Proof sketch

Start with Alon's triangle-free regular graphs $A(k)$ with order $\Theta(2^{3k})$, degree $\Theta(2^{2k})$, and all adjacency eigenvalues other than the top one of absolute value $O(2^k)$. Alon's Theorem 2.1 requires $k$ not divisible by $3$. For positive integers $j$, take $k_s=3(\ell-s+1)j+1$ for each $s=2,\ldots,\ell$, and enlarge every edge of $A(k_s)$ to an $s$-clique. Take $r_s$ copies of this graph, and use the disjoint union of all the copies as the host.

For a fixed $q$, the two-rooted $K_q$ density kernel vanishes on blocks with $s<q$. On each block with $s\ge q$, every edge has the same positive number of extensions to $K_q$ with the two endpoints fixed: the other vertices must be in that edge's unique maximal clique. Thus the block's eigenvalues are its adjacency eigenvalues times a positive factor depending on $s$, $q$ and the common host order. By Corollary 2.19 and Lemma 2.20, after removing the common host-order normalization, the leading eigenvalue in each surviving block is of order $2^{2k_s}$ and dominates its fourth, eighth and twelfth power sums. For $s>q$, the gap $k_q-k_s=3(s-q)j$ tends to infinity, so the blocks with $s=q$ dominate. There are $r_q$ identical leading eigenvalues from those blocks. Consequently the ratios tend to $r_q/r_q^2$ and $r_q/r_q^3$, respectively.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Homomorphism density in a graphon](../../../random-graphs/graph-limits/graphon-hom-density.md), including the step graphon of a finite graph.

## Proof depends on

- [Necklace densities as eigenvalue power sums](necklace-density-power-sums.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), §2.2, pp. 9–11: Definition 2.14, Proposition 2.15 and its proof, Definition 2.16 and Lemmas 2.17–2.20.
- N. Alon, “Explicit Ramsey graphs and orthonormal labelings”, *Electronic Journal of Combinatorics* 1 (1994), R12, [doi:10.37236/1192](https://doi.org/10.37236/1192), §2, Theorem 2.1: the triangle-free regular graph family and the restriction $3\nmid k$.
