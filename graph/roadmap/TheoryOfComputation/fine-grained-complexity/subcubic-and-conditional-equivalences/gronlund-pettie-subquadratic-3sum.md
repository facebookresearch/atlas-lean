# Grønlund–Pettie: 4-linear decision trees for 3SUM of depth O(n^{3/2}√log n)

Grønlund and Pettie showed that the decision-tree complexity of 3SUM is only order $n^{3/2}\sqrt{\log n}$, even with queries that are signs of linear combinations of at most four inputs, refuting the quadratic lower-bound conjecture in that model.

**Theorem (Grønlund–Pettie, 2018).** In 3SUM, given a list $A$ of $n \ge 2$ real numbers, decide whether $a + b + c = 0$ for some $a, b, c \in A$. A $4$-linear decision tree is a decision tree each of whose internal nodes evaluates the sign in $\{-, 0, +\}$ of a linear combination, with real coefficients, of at most four input numbers. Then 3SUM is decided by a $4$-linear decision tree of depth $O(n^{3/2}\sqrt{\log n})$.

## Expansion

Sort $A$ (this uses $O(n \log n)$ two-element comparisons) and split it into $n/g$ blocks $A_1, \dots, A_{n/g}$ of $g = \sqrt{n \log n}$ consecutive elements. *First phase.* By Fredman's trick, $a + b < a' + b'$ if and only if $a - a' < b' - b$, so the sorted order of every set $A_i + A_j$ is determined by the sorted order of the set $D$ of all differences $a - a'$ within blocks, which has $O(ng)$ elements; each comparison of two differences is the sign of a combination of at most four inputs. By Fredman's bound on sorting sets whose number of possible orders is $2^{O(ng)}$, $D$ can be sorted with $O(ng)$ such comparisons. *Second phase.* For each $a \in A$, search for a pair $b, c$ with $b + c = -a$ by walking along the staircase of block pairs $(A_i, A_j)$ that can contain such a pair, which visits $O(n/g)$ block pairs, and inside each block pair by binary search over the known sorted order of $A_i + A_j$, with $O(\log n)$ three-element sign queries. Three-way sign queries treat ties and repeated values uniformly, so no general-position assumption is needed. The total depth is $O(ng + n \cdot (n/g) \cdot \log n) = O(n^{3/2}\sqrt{\log n})$.

Context. Grønlund and Pettie also gave real-RAM algorithms (with additions, subtractions and comparisons of reals at unit cost, together with standard word-RAM operations on $O(\log n)$-bit integers and indices for table lookup): a deterministic one in time $O(n^2/(\log n/\log\log n)^{2/3})$ and a randomized one whose time is $O(n^2 (\log\log n)^2/\log n)$ with high probability. A main-branch page already records the qualitative subquadratic algorithms, including Chan's faster algorithm; the theorem above is the decision-tree separation, which shows that the conjectured $\Omega(n^2)$ bound for 3SUM fails for $4$-linear decision trees, a different model from the real-RAM or word-RAM setting of the 3SUM conjecture. Later $k$-sparse decision trees of near-linear depth (Kane, Lovett and Moran) use $6$-sparse queries for 3SUM, so they do not subsume the $4$-linear bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear decision trees with three-way sign queries and their sparsity.
- Fredman's trick relating comparisons of sums to comparisons of differences, and Fredman's bound on the comparison complexity of sorting a set with few possible orders.
- The staircase search over block pairs and binary search in a known sorted order.

## Depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Proof depends on

- [The 3SUM, APSP and Orthogonal Vectors hypotheses](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Sources

- A. Grønlund and S. Pettie, "Threesomes, degenerates, and love triangles", Journal of the ACM 65(4) (2018), Article 22, [doi:10.1145/3185378](https://doi.org/10.1145/3185378) (Theorem 1.1, the subquadratic algorithms (the randomized bound holding with high probability) and the $4$-linear decision tree of depth $O(n^{3/2}\sqrt{\log n})$, with the decision-tree construction in the section on decision trees).
