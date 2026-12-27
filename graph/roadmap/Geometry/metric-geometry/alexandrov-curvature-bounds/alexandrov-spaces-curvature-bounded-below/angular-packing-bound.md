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
- [Comparison Angle](../four-point-comparison/comparison-angle.md)
- [Admissible comparison angles](../four-point-comparison/model-angle-defined.md)

## Proof depends on

- [Improving the tolerance of a strainer nearby](improving-a-strainer.md)
- [Angles of small triangles on finitely many segments](small-triangles-on-finitely-many-segments.md)
- [Local strainer index and Hausdorff dimension](local-strainer-dimension.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md)

## Expansion

In the initial case $m=n$, isolate the shift along the extra segment that produces an $(n+1,2\delta)$-strainer. Take $2\delta<1/(8(n+1))$ for the tolerance improvement. In the descending induction, track the finite family used for the simultaneous triangle estimates and the change of separation threshold.

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), Lemma 5.9, p. 19, and §§7.3–7.6, pp. 23–25, especially Lemmas 7.4–7.5 and the initial case in §7.6.
