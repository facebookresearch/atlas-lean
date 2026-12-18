# The between-group sum of squares is the squared length of a projection

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses $y_{i1}, \dots, y_{in_i}$, $N = n_1 + \dots + n_g$, and $y = (y_{ij}) \in \mathbb R^N$ is the response vector, with [group means](../group-mean.md) $\bar y_{i\bullet} = \frac1{n_i}\sum_j y_{ij}$ and grand mean $\bar y_{\bullet\bullet} = \frac1N\sum_{i,j}y_{ij}$. Give $\mathbb R^N$ the [inner product](../../../../Analysis/hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md) $\langle s, t\rangle = \sum_{i,j}s_{ij}t_{ij}$, let $M \subseteq \mathbb R^N$ be the [subspace](../../../../Algebra/modules/submodule.md) of the vectors that are constant within each group, $\mathbf 1$ the vector whose entries are all $1$, and $P$ the [orthogonal projection](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md) of $\mathbb R^N$ onto the [orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-complement.md) $M \cap \mathbf 1^\perp = \{t \in M : \langle t, \mathbf 1\rangle = 0\}$ of $\mathbf 1$ in $M$, a finite-dimensional and so [complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md) subspace. Then $Py$ has the entries $(Py)_{ij} = \bar y_{i\bullet} - \bar y_{\bullet\bullet}$, and

$$\|Py\|^2 = \sum_{i=1}^g n_i(\bar y_{i\bullet} - \bar y_{\bullet\bullet})^2 ,$$

the [between-group sum of squares](../analysis-of-variance/sum-sq-between.md) of $y$.

## Depends on

- [Group mean of observations](../group-mean.md)
- [Between-group sum of squares](../analysis-of-variance/sum-sq-between.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-complement.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md)

## Proof depends on

- [The increment of nested projections is a projection](../analysis-of-variance/increment-projection-eq.md): the line of $\mathbf 1$ lies in $M$, so $Py$ is the projection of $y$ onto $M$ minus its projection onto that line.
- [Least-squares fitted values are the orthogonal projection onto the column space](../../ordinary-least-squares/fitted-values-are-the-orthogonal-projection.md) and [A saturated cell-indicator regression reproduces cell means](../../ordinary-least-squares/saturated-cell-regression-reproduces-cell-means.md): $M$ is the column space of the group-indicator matrix, so the projection of $y$ onto $M$ has the entries $\bar y_{i\bullet}$.
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): with $u = N^{-1/2}\mathbf 1$, the projection of $y$ onto the line of $\mathbf 1$ is $\bar y_{\bullet\bullet}\mathbf 1$.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=587), W. H. Freeman, 2000: App. A.2, pp. 566–568 (the sum of squares of the model subspace $M \cap 1^\perp$, the model corrected for the grand mean, is $(Y - \bar y1)'(Y - \bar y1)$, where $Y$ is the projection of $y$ onto $M$); App. A.3, pp. 569–570 (it is the between treatments sum of squares); App. A.8, p. 579; §3.4, p. 40 (group means and grand mean), §3.5, p. 45 (the fitted values of the separate means model are the group means), §3.6, p. 46 (the treatment sum of squares $\sum_i n_i(\bar y_{i\bullet} - \bar y_{\bullet\bullet})^2$); read in the author's 2010 PDF, whose page numbers are used.
