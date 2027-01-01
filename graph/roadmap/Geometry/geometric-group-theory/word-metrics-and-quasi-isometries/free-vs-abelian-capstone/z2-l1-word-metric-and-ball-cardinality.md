# The l_1 word metric and exact ball cardinality of Z^2

In the free abelian group $\mathbb{Z}^2 = \langle a, b \mid [a, b] = 1 \rangle$ with standard generating set $S = \{a, b\}$, the Cayley graph is the square lattice grid with the $\ell_1$ metric, and the closed ball of integer radius $R \ge 0$ has exact cardinality $2R^2 + 2R + 1$.

Identify $\mathbb{Z}^2 = \langle a, b \mid [a, b] = 1 \rangle$ with the additive lattice $\mathbb{Z} \times \mathbb{Z}$ via $a^x b^y \mapsto (x, y)$.

**Theorem.** With respect to $S = \{a, b\}$:

1. The word length of $(x, y) \in \mathbb{Z}^2$ is $|(x, y)|_S = |x| + |y|$, so the Cayley graph metric is the $\ell_1$ (Manhattan) metric:

    $$
    d_S\bigl((x_1, y_1), (x_2, y_2)\bigr) = |x_1 - x_2| + |y_1 - y_2|.
    $$

2. For every integer $k \ge 1$, the sphere $S_{\mathbb{Z}^2}(k) = \{(x, y) \in \mathbb{Z}^2 : |x| + |y| = k\}$ has exact cardinality $|S_{\mathbb{Z}^2}(k)| = 4k$, while $|S_{\mathbb{Z}^2}(0)| = 1$.

3. For every integer $R \ge 0$, the closed ball $B_{\mathbb{Z}^2, S}(R)$ of all $(x, y) \in \mathbb{Z}^2$ with $|x| + |y| \le R$ has exact cardinality

    $$
    |B_{\mathbb{Z}^2, S}(R)| = 1 + \sum_{k=1}^{R} 4k = 1 + 4 \cdot \frac{R(R+1)}{2} = 2R^2 + 2R + 1.
    $$

    In particular, $\mathbb{Z}^2$ has quadratic polynomial growth.

**Proof.** Every word over $\{a^{\pm 1}, b^{\pm 1}\}$ evaluating to $(x, y)$ contains at least $|x|$ letters from $\{a, a^{-1}\}$ and at least $|y|$ letters from $\{b, b^{-1}\}$, so $|(x, y)|_S \ge |x| + |y|$; the word $a^x b^y$ attains equality. For $k \ge 1$, partitioning the solutions to $|x| + |y| = k$ into four disjoint quadrants $(x > 0, y \ge 0)$, $(x \le 0, y > 0)$, $(x < 0, y \le 0)$, and $(x \ge 0, y < 0)$ gives $k$ lattice points in each quadrant, hence $|S_{\mathbb{Z}^2}(k)| = 4k$. Summing over $k = 0, 1, \dots, R$ gives $|B_{\mathbb{Z}^2, S}(R)| = 1 + 2R(R+1) = 2R^2 + 2R + 1$.

## Depends on

- [Cayley graph path metric and word metric equivalence](../cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)
- [Growth function of a generating family](../../growth-of-groups/growth.md)
- [Polynomial growth](../../growth-of-groups/has-polynomial-growth.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Cayley graph path metric and word metric equivalence](../cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)
- [Growth function of a generating family](../../growth-of-groups/growth.md)
- [Word length in the infinite cyclic group](../../actions-and-coarse-geometry/comparing-generating-sets/word-length-int-generators.md)

## Sources

- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 6 (Section 6.1).
- Matt Clay and Dan Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton University Press, 2017, [publisher catalog](https://press.princeton.edu/books/paperback/9780691158662/office-hours-with-a-geometric-group-theorist), Chapter 1.
