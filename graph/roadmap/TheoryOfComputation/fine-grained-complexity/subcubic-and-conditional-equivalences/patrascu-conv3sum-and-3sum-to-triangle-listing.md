# Pătrașcu's reduction from Convolution-3SUM to triangle listing

Convolution-3SUM subquadratically reduces to listing $m$ triangles in an $m$-edge graph, showing (via 3SUM $\to$ Convolution-3SUM) that any $O(m^{4/3 - \varepsilon})$ algorithm for listing $m$ triangles refutes the 3SUM Hypothesis.

## Statement

Assume the 3SUM Hypothesis (and hence the $n^{2 - o(1)}$ lower bound for Convolution-3SUM). Then for every constant $\varepsilon > 0$, there is no $O(m^{4/3 - \varepsilon})$-time algorithm that, given an $m$-edge graph, lists up to $t = m$ triangles (or all triangles if fewer than $m$ exist). Combined with triangle-listing reductions to offline Set Disjointness and dynamic reachability (Pătrașcu; Kopelowitz–Pettie–Porat), this yields polynomial conditional lower bounds for sparse graph and dynamic data-structure problems.

## Expansion

Decompose the Pătrașcu and Kopelowitz–Pettie–Porat reduction chain into three modules:

1. *3SUM to Convolution-3SUM*: apply Chan–He's deterministic reduction (or Pătrașcu's almost-linear hashing into $R$ buckets producing $O((n / R)^2)$ Convolution-3SUM subproblems of size $O(R)$) to reduce 3SUM of size $n$ to Convolution-3SUM.
2. *Convolution-3SUM to tripartite triangle listing*: partition array indices into $n / B$ blocks of size $B$ and build an $m$-edge tripartite graph whose triangles correspond to candidate triples $(i, j, i + j)$ under a linear hash family.
3. *False-positive load balancing*: bound the expected number of false-positive hash collisions so that total triangle count stays $O(m)$ with $m = \Theta(n^{3/2})$, deriving the $m^{4/3 - o(1)}$ lower bound for listing $t = m$ triangles.

- Define the hash family of Dietzfelbinger used in the reductions: for a random odd $w$-bit integer $a$, where $w$ is the word size, $h(x)$ is the high-order $s$ bits of $a \cdot x \bmod 2^w$, a value in $\{0, \dots, 2^s - 1\}$ (Pătrașcu, 2010, §2.1, proof of Theorem 10).
- Prove that for all $x$ and $y$, either $h(x) + h(y) = h(x + y)$ or $h(x) + h(y) + 1 = h(x + y)$, modulo $2^s$ (Pătrașcu, 2010, §2.1, proof of Theorem 10, almost linearity).
- Prove that for $x + y \ne z$ the probability over $a$ that $h(z) \in h(x) + h(y) + \{0, 1\} \pmod{2^s}$ is $O(1/2^s)$ (used without proof in Pătrașcu, 2010, §2.1, proof of Theorem 10, citing Baran, Demaine and Pătrașcu, Subquadratic algorithms for 3SUM, 2008).
- Prove that when $n$ distinct integers are placed into $R = 2^s$ buckets by a random function of the family, in expectation at most $O(R)$ of them lie in buckets with more than $3n/R$ items (used without proof in Pătrașcu, 2010, §2.1, proof of Theorem 10, citing Baran, Demaine and Pătrașcu, Subquadratic algorithms for 3SUM, 2008).
- Prove that for a set $S$ of $n$ integers and an element $z \in S$ one can decide in $O(n)$ expected time whether $z$ takes part, in any role, in a triple $x + y = z$ of distinct elements of $S$ (used without proof in Pătrașcu, 2010, §2.1, proof of Theorem 10, citing Baran, Demaine and Pătrașcu, Subquadratic algorithms for 3SUM, 2008).
- Prove that if 3SUM requires $\Omega(n^2/f(n))$ expected time, then Convolution-3SUM requires $\Omega\big(n^2/f^2(n \cdot f(n))\big)$ expected time (stated without proof in Pătrașcu, 2010, §2.1, Theorem 10).
- Prove that, after hashing the values of a Convolution-3SUM instance of size $n$ into the range $[R]$, the expected number of index pairs $i, j$ with $A[i] + A[j] \ne A[i + j]$ that pass the test $h(A[i]) + h(A[j]) \in h(A[i + j]) - \{0, 1\} \pmod R$ is $O(n^2/R)$ (Pătrașcu, 2010, §2.1, few false positives, and §2.2, proof of Lemma 11).
- Prove that, when every bucket $\{i : h(A[i]) = x\}$ has $O(n/R)$ elements, the algorithm of the proof of Lemma 11 decides Convolution-3SUM in expected time $O(nR + n^3/R^2)$ plus the cost of its $2nR$ set-intersection questions (Pătrașcu, 2010, §2.2, proof of Lemma 11).
- Prove that $O(nR + n^3/R^2) = o(n^2/f(n))$ when $\omega(\sqrt{n f(n)}) < R < o(n/f(n))$ (Pătrașcu, 2010, §2.2, proof of Lemma 11).
- Prove that these intersection questions are the edges between the parts $A = B = [R] \times [\sqrt n]$ of a tripartite graph with third part $C = [n]$, in which $(x, i) \in A$ is adjacent to $j \in C$ when $j \in B(x) - i$ and $(x, i) \in B$ is adjacent to $j \in C$ when $j \in B(x) + i\sqrt n$ (Pătrașcu, 2010, §2.2, proof of Lemma 11).
- Prove that in this graph an intersection question has a nonempty answer exactly when its edge lies on a triangle (Pătrașcu, 2010, §2.2, proof of Lemma 11).
- Prove that if Convolution-3SUM requires $\Omega(n^2/f(n))$ expected time and $\omega(\sqrt{n \cdot f(n)}) < R < o(n/f(n))$, then $\Omega(n^2/f(n))$ expected time is needed to report $O(n^2/R)$ triangles in a tripartite graph with parts of sizes $|A| = |B| = R\sqrt n$ and $|C| = n$, in which each vertex of $A \cup B$ has $O(n/R)$ neighbors in $C$ and there are $O(nR)$ edges between $A$ and $B$ (stated without proof in Pătrașcu, 2010, §2.2, Lemma 11).
- Prove that with $f(n) = n^{o(1)}$ and $R = n^{0.5 + o(1)}$ the graph of Lemma 11 has $n^{1 + o(1)}$ vertices, $m = n^{1.5 + o(1)}$ edges and $o(n^{1.5})$ triangles to report (Pătrașcu, 2010, §2.2, the derivation of Theorem 5 after Lemma 11).
- Prove that for $m = n^{1.5 + o(1)}$, $n^{2 - o(1)} = m^{4/3 - o(1)}$ (Pătrașcu, 2010, §2.2, the derivation of Theorem 5 after Lemma 11).

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Convolution-3SUM](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/convolution-three-sum.md)
- [Chan-He: 3SUM reduces to polylogarithmically many Convolution-3SUM instances](../../../ComputerScience/algebraic-and-numerical-algorithms/three-sum-reductions/chan-he-reduction.md)
- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)

## Sources

- M. Pătrașcu, "Towards polynomial lower bounds for dynamic problems", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 603–610, 2010, Theorem 1, [https://doi.org/10.1145/1806689.1806772](https://doi.org/10.1145/1806689.1806772).
- T. Kopelowitz, S. Pettie, and E. Porat, "Higher lower bounds from the 3SUM conjecture", *Proceedings of the 27th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, pp. 1272–1287, 2016, [https://doi.org/10.1137/1.9781611974331.ch89](https://doi.org/10.1137/1.9781611974331.ch89).
- M. Pătrașcu, "Towards polynomial lower bounds for dynamic problems", *Proceedings of the 42nd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 603–610, 2010; read in the author-hosted copy <http://people.csail.mit.edu/mip/papers/mp-3sum/paper.pdf> (the STOC'10 camera-ready with its ACM copyright block, SHA-256 26cf828ca12631c96d077e51a297ca80e766472813cafbd0174416156bdb93d4). It numbers its results Theorems 2–5, Observation 8, Theorem 10 and Lemma 11 (it has no Theorem 1); the step locators follow it.
