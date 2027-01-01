# Exact ball growth contrast between F_2 and Z^2

On the standard generating set $S = \{a, b\}$, the closed ball of integer radius $R \ge 0$ has exact cardinality $2 \cdot 3^R - 1$ in the free group $F_2 = \langle a, b \rangle$ (exponential growth) versus $2R^2 + 2R + 1$ in $\mathbb{Z}^2 = \langle a, b \mid [a, b] = 1 \rangle$ (quadratic growth), proving that $F_2$ and $\mathbb{Z}^2$ are not quasi-isometric.

**Theorem.** Let $S = \{a, b\}$ be the standard two-element generating set of $F_2 = \langle a, b \rangle$ and of its abelianization $\mathbb{Z}^2 = \langle a, b \mid [a, b] = 1 \rangle$. Then for every integer $R \ge 0$:

$$
|B_{F_2, S}(R)| = 2 \cdot 3^R - 1,
\qquad
|B_{\mathbb{Z}^2, S}(R)| = 2R^2 + 2R + 1.
$$

At $R = 0$ both equal $1$ and at $R = 1$ both equal $5$; they separate strictly for all $R \ge 2$ ($17 > 13$ at $R = 2$, $53 > 25$ at $R = 3$, $161 > 41$ at $R = 4$, and $485 > 61$ at $R = 5$). Consequently, $F_2$ has exponential growth rate $\lim_{R \to \infty} |B_{F_2, S}(R)|^{1/R} = 3$ whereas $\mathbb{Z}^2$ has quadratic polynomial growth (growth rate $1$), so $F_2$ is not quasi-isometric to $\mathbb{Z}^2$.

**Proof.** In the $4$-regular Cayley tree $\operatorname{Cay}(F_2, S)$, each reduced word of length $k \ge 1$ has $4$ choices for its first letter in $\{a, a^{-1}, b, b^{-1}\}$ and $3$ choices (excluding the inverse of the preceding letter) for each of the remaining $k - 1$ letters, giving exact sphere size $|S_{F_2, S}(k)| = 4 \cdot 3^{k-1}$. Summing the geometric series for $R \ge 1$ yields

$$
|B_{F_2, S}(R)| = 1 + \sum_{k=1}^{R} 4 \cdot 3^{k-1} = 1 + 4 \cdot \frac{3^R - 1}{3 - 1} = 2 \cdot 3^R - 1,
$$

which also holds at $R = 0$ ($2 \cdot 3^0 - 1 = 1$). The formula $|B_{\mathbb{Z}^2, S}(R)| = 2R^2 + 2R + 1$ follows from counting lattice points with $|x| + |y| \le R$. Because polynomial growth is a quasi-isometry invariant and $2 \cdot 3^R - 1$ grows faster than every polynomial in $R$, no quasi-isometry exists between $F_2$ and $\mathbb{Z}^2$.

**Hypothesis-removal check (growth).** Adding the single commutator relation $[a, b] = 1$ to $F_2 = \langle a, b \rangle$ identifies four distinct pairs of reduced length-$2$ words ($ab = ba$, $ab^{-1} = b^{-1}a$, $a^{-1}b = ba^{-1}$, $a^{-1}b^{-1} = b^{-1}a^{-1}$), collapsing the radius-$2$ sphere from $12$ to $8$ and reducing exponential ball growth $2 \cdot 3^R - 1$ to quadratic polynomial growth $2R^2 + 2R + 1$.

## Depends on

- [The l_1 word metric and exact ball cardinality of Z^2](z2-l1-word-metric-and-ball-cardinality.md)
- [Growth function of a free group with respect to a free basis](../../growth-types-and-exponential-growth/exponential-growth/growth-of-free-groups.md)
- [Polynomial growth is a quasi-isometry invariant](../../growth-types-and-exponential-growth/generators-and-growth-functions/of-quasi-isometric-embedding.md)
- [The Cayley graph of a free group with respect to a free basis is a tree](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/cayley-graph-of-a-free-group-is-a-tree.md)

## Proof depends on

- [The l_1 word metric and exact ball cardinality of Z^2](z2-l1-word-metric-and-ball-cardinality.md)
- [Growth function of a free group with respect to a free basis](../../growth-types-and-exponential-growth/exponential-growth/growth-of-free-groups.md)
- [Polynomial growth is a quasi-isometry invariant](../../growth-types-and-exponential-growth/generators-and-growth-functions/of-quasi-isometric-embedding.md)
- [The Cayley graph of a free group with respect to a free basis is a tree](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/cayley-graph-of-a-free-group-is-a-tree.md)

## Sources

- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 6 (Sections 6.1–6.2).
- Pierre de la Harpe, *Topics in Geometric Group Theory*, Chicago Lectures in Mathematics, University of Chicago Press, 2000, ISBN 978-0-226-31721-2, Chapter VI, Sections VI.A–VI.B.
