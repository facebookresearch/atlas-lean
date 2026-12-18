# Sums of squares of a complete set of orthogonal contrasts add to the between-group sum of squares

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses $y_{i1}, \dots, y_{in_i}$, $N = n_1 + \dots + n_g$, with [group means](../group-mean.md) $\bar y_{i\bullet} = \frac1{n_i}\sum_j y_{ij}$ and grand mean $\bar y_{\bullet\bullet} = \frac1N\sum_{i,j}y_{ij}$. Let $w^{(1)}, \dots, w^{(g-1)}$ be $g - 1$ [mutually orthogonal](orthogonal-contrasts.md) [contrasts](contrast.md): $\sum_i w^{(k)}_i = 0$ for each $k$, and $\sum_i w^{(k)}_iw^{(l)}_i/n_i = 0$ for $k \ne l$. The page assumes that each $w^{(k)}$ is nonzero, so that its [sum of squares](contrast-sum-of-squares.md) $SS_{w^{(k)}}$ is defined. Then for all responses $y_{ij}$,

$$\sum_{k=1}^{g-1} SS_{w^{(k)}} = \sum_{i=1}^g n_i(\bar y_{i\bullet} - \bar y_{\bullet\bullet})^2 ,$$

the [between-group sum of squares](../analysis-of-variance/sum-sq-between.md). For $g = 1$ the family is empty and both sides are $0$.

## Remarks

The source's claims beyond the statement above. In a one-factor analysis of variance, the sum of squares of a contrast can be as large as, but no larger than, the sum of squares between groups (App. A.8, p. 579).

## Depends on

- [Contrast in group means](contrast.md)
- [Orthogonal contrasts](orthogonal-contrasts.md)
- [Sum of squares of a contrast](contrast-sum-of-squares.md)
- [Group mean of observations](../group-mean.md)
- [Between-group sum of squares](../analysis-of-variance/sum-sq-between.md)

## Proof depends on

- [Vector of a contrast in the space of observations](contrast-vector-in-observation-space.md): $SS_{w^{(k)}} = \langle t_k, y\rangle^2/\|t_k\|^2$ for the vector $t_k = t(w^{(k)})$ of $w^{(k)}$ in $\mathbb R^N$.
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): with $u = t_k/\|t_k\|$, this is the squared length of the projection of $y$ onto the line of $t_k$.
- [Vectors of a complete set of orthogonal contrasts form an orthogonal basis](orthogonal-contrast-vectors-form-a-basis.md): the subspace $M \cap \mathbf 1^\perp$ of the vectors that are constant within each group and orthogonal to the vector $\mathbf 1$ of ones is the sum of the pairwise orthogonal lines of $t_1, \dots, t_{g-1}$.
- [Sums of squares of orthogonal subspaces add](sums-of-squares-of-orthogonal-subspaces-add.md): applied repeatedly, to the sum of the first lines and the next one, the squared length of the projection of $y$ onto $M \cap \mathbf 1^\perp$ is the sum of the squared lengths of its projections onto these lines.
- [The between-group sum of squares is the squared length of a projection](between-group-sum-of-squares-as-a-projection.md): that squared length is $\sum_i n_i(\bar y_{i\bullet} - \bar y_{\bullet\bullet})^2$.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=92), W. H. Freeman, 2000, §4.3, p. 72 (the statement, with Example 4.2, pp. 72–73), and App. A.7, pp. 578–579 (the proof: $M \cap 1^\perp = C(t^{(1)}) \oplus \dots \oplus C(t^{(r-1)})$, hence the sums of squares add); read in the author's 2010 PDF, whose page numbers are used.
