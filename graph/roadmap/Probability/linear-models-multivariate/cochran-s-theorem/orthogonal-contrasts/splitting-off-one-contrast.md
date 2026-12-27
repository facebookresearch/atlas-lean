# Splitting off one contrast from the between-group sum of squares

In a one-way layout let group $i$ have $n_i\ge 1$ real responses $y_{ij}$, for $1\le i\le g$ and $1\le j\le n_i$, with $g\ge 2$. Write $N=\sum_i n_i$, $\bar y_i=\sum_j y_{ij}/n_i$ and $\bar y=\sum_i n_i\bar y_i/N$. The between-group sum of squares is $B(y)=\sum_i n_i(\bar y_i-\bar y)^2$.

Let $y=(y_{ij})\in\mathbb R^N$ and give this space the Euclidean inner product. Let $V$ consist of the vectors that are constant within each group and whose entries sum to zero over all observations. Write $P_W$ for orthogonal projection onto a subspace $W$. Let $c\in\mathbb R^g$ be a nonzero contrast, so $\sum_i c_i=0$, and define $t\in\mathbb R^N$ by $t_{ij}=c_i/n_i$. Write $L=\operatorname{span}\{t\}$ and $t^\perp=\{x\in\mathbb R^N:\langle t,x\rangle=0\}$. Then

$$
SS(c)=\frac{(\sum_i c_i\bar y_i)^2}{\sum_i c_i^2/n_i}=\|P_L y\|^2,
\qquad B(y)=SS(c)+\|P_{V\cap t^\perp}y\|^2.
$$

For every such $c$, $SS(c)\le B(y)$. For each fixed $y$ this bound is attained. If the group means are not all equal, one maximizing contrast is given by $c_i=n_i(\bar y_i-\bar y)$. If they are all equal, every nonzero contrast has sum of squares zero.

## Depends on

- [Group mean of observations](../group-mean.md)
- [Between-group sum of squares](../analysis-of-variance/sum-sq-between.md)
- [Contrast in group means](contrast.md)
- [Sum of squares of a contrast](contrast-sum-of-squares.md)
- [Vector of a contrast in the space of observations](contrast-vector-in-observation-space.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [The between-group sum of squares is the squared length of a projection](between-group-sum-of-squares-as-a-projection.md)
- [Projection sum of squares in orthogonal directions](projection-sum-of-squares-in-orthogonal-directions.md)
- [Sum-of-squares split for nested projections](../analysis-of-variance/sum-sq-split-nested.md)
- [The increment of nested projections is a projection](../analysis-of-variance/increment-projection-eq.md)

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=599), W. H. Freeman, 2000, App. A.8, p. 579 (the contrast line, split, maximum and choice of the centered fit as the contrast direction); App. A.2, pp. 566–568 (model sum of squares as squared projection length); App. A.6–A.7, pp. 577–579 (group coefficients and observation-space vectors); §§3.5–3.6, pp. 45–46 (fitted values and treatment sum of squares); §4.2, p. 69 (contrast sum of squares). Page numbers refer to the author's 2010 PDF. The nonconstant case specifies when the direction chosen in App. A.8 is nonzero.
