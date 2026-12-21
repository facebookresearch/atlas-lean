# Duan-Pettie linear-time approximation for maximum weight matching in general graphs

There is a deterministic algorithm that, for every $\varepsilon \in (0, 1)$ and every finite graph with $n$ vertices, $m$ edges and nonnegative real edge weights, computes a $(1 - \varepsilon)$-approximate maximum weight matching in

$$
O\!\left(m \, \varepsilon^{-1} \log \varepsilon^{-1}\right)
$$

time. For each fixed $\varepsilon$ this is linear time, bypassing the $\widetilde{O}(m \sqrt{n})$ running time of the classical exact combinatorial algorithms for maximum cardinality and maximum weight matching.

## Proof sketch

The algorithm is a scaling primal-dual method for Edmonds' linear program with odd-set constraints: it maintains a matching, a laminar family of blossoms and duals $y_v, z_B$ that satisfy relaxed complementary slackness with a slack proportional to the current scale. Real weights are first scaled and rounded to small integers, at most $N$. The algorithm then runs $\log N + 1$ scales of geometrically decreasing granularity, each with $O(\varepsilon^{-1})$ rounds of augmentation along a maximal set of augmenting paths, blossom shrinking and dual adjustment, each round in $O(m)$ time; this alone gives $O(m \varepsilon^{-1} \log N)$ time. The linear-time version ignores an edge before the first scale in which it can be eligible and, outside blossoms, after $\log \varepsilon'^{-1}$ further scales, where $\varepsilon' = \Theta(\varepsilon)$; so the number of scales is not reduced, but each edge actively participates in only $\log \varepsilon'^{-1} + 1$ of them, which gives the total $O(m \varepsilon^{-1} \log \varepsilon^{-1})$. At the end, the relaxed conditions together with weak duality for the matching linear program bound the loss by an $\varepsilon$ fraction of the optimum.

## Depends on

- [Is Approximate Maximum Weight Matching](approximate-maximum-weight-matching.md)
- [Matching Weight](matching-weight.md)

## Proof depends on

- [Edmonds' perfect matching polytope theorem](../../matching-polytope/perfect-matching-polytope-eq.md)
- [Edmonds' blossom shrinking lemma](edmonds-blossom-shrinking-lemma.md)
- [Correctness and running time of Edmonds' cardinality blossom algorithm](edmonds-cardinality-blossom-algorithm.md)
- [Alternating forest of a matching](../blossom-contraction/is-matching-forest.md)
- [Outer and inner vertices of a matching forest](../blossom-contraction/has-forest-parity.md)
- [Blossom of a matching](../blossom-contraction/is-matching-blossom.md)
- [Contracted matching of a blossom](../blossom-contraction/blossom-contraction.md)
- [Matching polytope](../../matching-polytope/matching-polytope.md)

## Sources

- R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight Matching", Journal of the ACM 61(1), Article 1 (2014): Theorem 3.12 in §3.3 for the approximation guarantee and the running time; for the proof sketch, §2 (pp. 1:8–1:9) for the rounding of real weights, Lemma 2.3 for the approximate optimality conditions and Theorem 3.8 for the $O(m \varepsilon^{-1} \log N)$ version.
- Background, not a source for the statement above: R. Duan, S. Pettie and H.-H. Su, "Scaling Algorithms for Weighted Matching in General Graphs", ACM Transactions on Algorithms 14 (2018) (not read; unverified), extended abstract in SODA 2017; its arXiv abstract (arXiv:1411.1919) describes an exact scaling algorithm for maximum weight perfect matching in $O(m \sqrt{n} \log(nN))$ time.
