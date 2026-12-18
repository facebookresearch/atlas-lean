# Pătrașcu's reduction from Convolution-3SUM to triangle listing

Convolution-3SUM subquadratically reduces to listing $m$ triangles in an $m$-edge graph, showing (via 3SUM $\to$ Convolution-3SUM) that any $O(m^{4/3 - \varepsilon})$ algorithm for listing $m$ triangles refutes the 3SUM Hypothesis.

## Statement

Assume the 3SUM Hypothesis (and hence the $n^{2 - o(1)}$ lower bound for Convolution-3SUM). Then for every constant $\varepsilon > 0$, there is no $O(m^{4/3 - \varepsilon})$-time algorithm that, given an $m$-edge graph, lists up to $t = m$ triangles (or all triangles if fewer than $m$ exist). Combined with triangle-listing reductions to offline Set Disjointness and dynamic reachability (Pătrașcu; Kopelowitz–Pettie–Porat), this yields polynomial conditional lower bounds for sparse graph and dynamic data-structure problems.

## Expansion

Decompose the Pătrașcu and Kopelowitz–Pettie–Porat reduction chain into three modules:

1. *3SUM to Convolution-3SUM*: apply Chan–He's deterministic reduction (or Pătrașcu's almost-linear hashing into $R$ buckets producing $O((n / R)^2)$ Convolution-3SUM subproblems of size $O(R)$) to reduce 3SUM of size $n$ to Convolution-3SUM.
2. *Convolution-3SUM to tripartite triangle listing*: partition array indices into $n / B$ blocks of size $B$ and build an $m$-edge tripartite graph whose triangles correspond to candidate triples $(i, j, i + j)$ under a linear hash family.
3. *False-positive load balancing*: bound the expected number of false-positive hash collisions so that total triangle count stays $O(m)$ with $m = \Theta(n^{3/2})$, deriving the $m^{4/3 - o(1)}$ lower bound for listing $t = m$ triangles.

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Chan-He: 3SUM reduces to polylogarithmically many Convolution-3SUM instances](../../../ComputerScience/algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/three-sum-reductions/chan-he-reduction.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Sources

- M. Pătrașcu, "Towards polynomial lower bounds for dynamic problems", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 603–610, 2010, Theorem 1, [https://doi.org/10.1145/1806689.1806772](https://doi.org/10.1145/1806689.1806772).
- T. Kopelowitz, S. Pettie, and E. Porat, "Higher lower bounds from the 3SUM conjecture", *Proceedings of the 27th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, pp. 1272–1287, 2016, [https://doi.org/10.1137/1.9781611974331.ch89](https://doi.org/10.1137/1.9781611974331.ch89).
