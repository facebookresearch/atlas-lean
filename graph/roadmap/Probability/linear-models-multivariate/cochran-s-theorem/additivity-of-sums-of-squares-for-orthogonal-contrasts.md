# Additivity of sums of squares for orthogonal contrasts

In a balanced one-way layout with $g$ groups of $m \ge 1$ observations, let $c_1, \dots, c_q$ ($1 \le q \le g - 1$) be nonzero contrast vectors in $\mathbb{R}^g$ (each summing to zero) that are mutually orthogonal, and let $SS(c) = m(\sum_j c_j \bar y_j)^2/\sum_j c_j^2$. Then $\sum_k SS(c_k)$ is the squared length of the projection of the vector of group means, scaled by $\sqrt m$, onto the span of $c_1, \dots, c_q$, so it is at most the between-group sum of squares $m\sum_j(\bar y_j - \bar y)^2$; it equals it for every response vector exactly when $q = g - 1$, so that the contrasts span the space of contrasts. With unequal group sizes $n_j \ge 1$ the same holds with $SS(c) = (\sum_j c_j\bar y_j)^2/\sum_j (c_j^2/n_j)$, orthogonality $\sum_j c_jd_j/n_j = 0$, and between-group sum of squares $\sum_j n_j(\bar y_j - \bar y)^2$ with $\bar y$ the size-weighted grand mean.

## Depends on

- [Contrast in group means](orthogonal-contrasts/contrast.md)
- [Sum of squares of a contrast](orthogonal-contrasts/contrast-sum-of-squares.md)
- [Orthogonal contrasts](orthogonal-contrasts/orthogonal-contrasts.md)
- [Group mean of observations](group-mean.md)
- [Between-group sum of squares](analysis-of-variance/sum-sq-between.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md)
- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [Sums of squares of a complete set of orthogonal contrasts add to the between-group sum of squares](orthogonal-contrasts/orthogonal-contrast-sums-of-squares-add-to-the-between-group-sum.md): the case $q = g - 1$ of the equality, for any group sizes.
- [Vector of a contrast in the space of observations](orthogonal-contrasts/contrast-vector-in-observation-space.md)
- [Projection sum of squares in orthogonal directions](orthogonal-contrasts/projection-sum-of-squares-in-orthogonal-directions.md): in observation space the directions are the vectors $t(c_k)$ and the input is $y$; in the balanced group-means formulation the directions are $c_k$ and the input is $\sqrt m\,(\bar y_1,\ldots,\bar y_g)$.
- [Splitting off one contrast from the between-group sum of squares](orthogonal-contrasts/splitting-off-one-contrast.md): the bound for $q=1$, including unequal group sizes.
- [Sums of squares of orthogonal subspaces add](orthogonal-contrasts/sums-of-squares-of-orthogonal-subspaces-add.md)
- [Vectors of a complete set of orthogonal contrasts form an orthogonal basis](orthogonal-contrasts/orthogonal-contrast-vectors-form-a-basis.md)
- [The between-group sum of squares is the squared length of a projection](orthogonal-contrasts/between-group-sum-of-squares-as-a-projection.md)
- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Sum-of-squares split for nested projections](analysis-of-variance/sum-sq-split-nested.md)
- [An orthogonal projection determines its subspace](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/projection-determines-subspace.md): for the equality condition with the quantifier over all response vectors.
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md): for the number of directions needed to span the contrast subspace.

## Expansion

The complete-family equality and the projection identity and bound for a single contrast have separate pages. The projection formula under `## Proof depends on` concerns arbitrary orthogonal directions. The remaining statements to settle in the one-way layout are:

- for $2 \le q < g - 1$, that $\sum_k SS(c_k)$ is the squared length of the projection of $y$ onto the span of $t(c_1),\ldots,t(c_q)$ in observation space and is at most the between-group sum of squares;
- that equality for every response vector forces $q = g - 1$;
- in the balanced case, that this squared length is the squared length of the projection of $\sqrt m\,(\bar y_1, \dots, \bar y_g)$ onto the span of $c_1, \dots, c_q$ in $\mathbb R^g$; for unequal group sizes the statement above does not say onto which span the group means are projected.

Leads: Oehlert, App. A.4 (pp. 571–572), and App. A.8 (p. 579), which proves the bound for one contrast; Nettleton's notes, slides 5–6, which split $\hat\beta'C'[C(X'X)^-C']^{-1}C\hat\beta$ in a general linear model, for $q$ pairwise orthogonal estimable linear combinations $c_k'\beta$ forming a matrix $C$ of rank $q$, into the sums $(c_k'\hat\beta)^2/c_k'(X'X)^-c_k$; H. Scheffé, *The Analysis of Variance*, Wiley, 1959; G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, 2nd ed., Wiley, 2003; R. Christensen, *Plane Answers to Complex Questions*.

## Sources

- D. Nettleton, *Statistics 510*, notes 9 "Orthogonal linear combinations, contrasts, and additional partitioning of ANOVA sums of squares", Iowa State University, 2019, <https://dnett.github.io/S510/09OrthogonalContrasts.pdf>, slides 2–6
- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=91), W. H. Freeman, 2000, §4.3, pp. 71–72, and App. A.4, A.7 and A.8, pp. 570–579 (read in the author's 2010 PDF, whose page numbers are used)
