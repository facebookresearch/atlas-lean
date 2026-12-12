# Kane–Lovett–Moran: near-optimal linear decision trees for k-SUM

Kane, Lovett and Moran showed that k-SUM has linear decision trees of near-linear depth that only compare two sums of k inputs, and more generally that point location in arrangements of hyperplanes with small integer coefficients is possible with near-linear-depth comparison queries.

**Theorem (Kane–Lovett–Moran, 2019).** A query of a linear decision tree on input $x \in \mathbb{R}^n$ evaluates the sign $\operatorname{sign}(\langle a, x\rangle) \in \{-, 0, +\}$ for a vector $a \in \mathbb{R}^n$.

1. For every fixed $k \ge 2$ and all $n \ge 2$, the $k$-SUM problem on $x \in \mathbb{R}^n$ (decide whether $x_{i_1} + \cdots + x_{i_k} = 0$ for some $i_1 < \cdots < i_k$) is decided by a linear decision tree of depth $O(k n \log^2 n)$ whose query vectors all have coefficients in $\{-1, 0, 1\}$ and at most $2k$ nonzero entries (each query compares two sums of at most $k$ coordinates).
2. Let $H$ be a finite nonempty set of hyperplanes through the origin in $\mathbb{R}^n$ with normal vectors in $\mathbb{Z}^n$ whose entries have absolute value at most $w \ge 1$. Then the cell of the arrangement of $H$ containing an input $x$ (the vector of signs $\operatorname{sign}(\langle h, x\rangle)$, $h \in H$) can be determined by a linear decision tree of depth $O(n \log(2nw) \log(2|H|))$ whose queries are normals of hyperplanes in $H$ or differences $h - h'$ of two such normals. (For $|H| = 1$ one query is necessary and suffices.)

## Expansion

The key notion is inference dimension: a set $H$ has inference dimension $d$ if for every $x$ and every subset $S \subseteq H$ of size $d$ the sign of some $h \in S$ can be inferred from the signs of the other elements of $S$ and of the comparisons $h' - h''$ with $h', h'' \in S$. Kane, Lovett and Moran prove that hyperplanes with integer normals bounded by $w$ have inference dimension $O(n \log(2nw))$, via a combinatorial lemma on sums of bounded integer vectors.

All queries are three-way sign comparisons, and ties between equal values $\langle h, x\rangle = \langle h', x\rangle$ are broken deterministically by a fixed order on $H$. Sorting a set $S \subseteq H$ by the values $\langle h, x\rangle$ uses Fredman's lemma on realizable orders: as $x$ ranges over $\mathbb{R}^n$, the sign pattern of the $\binom{|S|}{2}$ differences $h - h'$ is determined by the cell of an arrangement of at most $|S|^2$ hyperplanes in $\mathbb{R}^n$, so at most $|S|^{O(n)}$ orders are realizable, $\log(\#\text{orders}) = O(n\log|S|)$, and Fredman's lemma sorts with $O(|S| + n\log|S|)$ comparisons (an ordinary comparison sort could spend an extra factor $\log|S|$). Theorem 1.7 of the source gives a randomized tree: with $d = O(n\log(2nw))$ the inference dimension, draw a random sample $S \subseteq H$ of size $O(d)$, query the signs of its elements and sort it as above, at cost $O(d + n\log d)$; from these answers the signs of a constant fraction of the remaining hyperplanes can be inferred in expectation, and the procedure recurses on the uninferred ones, $O(\log(2|H|))$ times, for total depth $O((d + n\log d)\log(2|H|)) = O(n\log(2nw)\log(2|H|))$. Theorem 1.8 removes the randomness: by a double-sampling argument (Lemma 5.2 of the source) there is a fixed sample of size $O(d + n\log d)$ from which a constant fraction of the remaining hyperplanes is inferred for every input $x$ simultaneously; since a linear decision tree is nonuniform, the tree may use these fixed samples, and its depth is $O((d + n\log(nd))\log(2|H|))$, which is again $O(n\log(2nw)\log(2|H|))$. For $k$-SUM, the hyperplanes $x_{i_1} + \cdots + x_{i_k} = 0$ have $0/1$ normals with $w = 1$ and $|H| \le n^k$, and the comparisons between two of them are exactly the $2k$-sparse $\{-1, 0, 1\}$ queries.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear decision trees with three-way sign queries and point location in hyperplane arrangements.
- Inference dimension and its bound for hyperplanes with bounded integer coefficients.
- Fredman's lemma on sorting with few realizable orders, the randomized recursion (Theorem 1.7) and the double-sampling derandomization (Lemma 5.2 and Theorem 1.8).

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Sources

- D. M. Kane, S. Lovett and S. Moran, "Near-optimal linear decision trees for k-SUM and related problems", Journal of the ACM 66(3) (2019), Article 16, [doi:10.1145/3285953](https://doi.org/10.1145/3285953) (Theorems 1.7 and 1.8 (randomized point location and its derandomization by double sampling, with Lemma 5.2 for the common sample) and Corollary 1.9 ($k$-SUM)).
