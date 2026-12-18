# Angular packing in the presence of a strainer

For integers $n\ge1$ and $0\le m\le n$ and each $\varepsilon>0$, there exist $\delta>0$ and a positive integer $N$, depending only on $n,m,\varepsilon$, with the following property.

Let $X$ be an $n$-dimensional Alexandrov space of curvature at least $\kappa\in\mathbb R$ and let $(a_i,b_i)_{i=1}^m$ be an $(m,\delta)$-strainer at $p\in X$. Write $A(x,y)$ for the comparison angle of curvature $\kappa$ at $p$ with endpoints $x,y$. A family $c_1,\ldots,c_k$ of points other than $p$ with all displayed angles admissible and

$$
\min\{A(c_j,a_i),A(c_j,b_i)\}>\frac\pi2-\delta,\qquad A(c_j,c_l)>\varepsilon\quad(j\ne l)
$$

for all applicable indices satisfies $k<N$. When $m=0$ only the separation condition remains.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Comparison strainers at a point](comparison-strainers.md)
- [Comparison angle](../four-point-comparison/comparison-angle.md)
- [Admissible comparison angles](../four-point-comparison/model-angle-defined.md)

## Proof depends on

- [Local strainer index and Hausdorff dimension](local-strainer-dimension.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md)

## Expansion

Separate the small-triangle estimate for a finite family of segments from the descending induction on strainer size. The initial case uses the obstruction to one more pair in dimension $n$.

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), §§7.3–7.6, pp. 23–25, especially Lemma 7.4.
