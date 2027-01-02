# The hyperplane concentration bound for distinct distances

Fix an integer $d\ge 3$. For a nonempty finite set $A\subset\mathbb R^d$,
write $t(A)$ for the maximum, over $v\in A$, of the number of distinct
Euclidean distances from $v$ to $A\setminus\{v\}$. Write $g(A)$ for the
number of distinct positive distances among all pairs in $A$. In dimension
$j$, write $t_j(m)$ and $g_j(m)$ for the minima of the corresponding counts
over sets of $m$ distinct points in $\mathbb R^j$.

There are $c_d>0$ and an integer $N_d\ge 2$, depending only on $d$, with
the following property. If $A$ has $n\ge N_d$ distinct points and $m$ is
the largest number of those points lying in an affine hyperplane of
dimension $d-1$, then

$$
t(A)\ge c_d\max\left\{\frac{n}{m^{(d-1)/d}},\ t_{d-1}(m)\right\}.
$$

The same assertion holds with $g(A)$ and $g_{d-1}(m)$ in place of
$t(A)$ and $t_{d-1}(m)$, respectively. In particular, the point set need
not span the ambient space.

## Depends on

- [Affine hyperplanes](../../../../part-01/points-and-spanned-hyperplanes/is-affine-hyperplane.md).
- [Number of distinct distances from a point](../../../../part-01/distinct-and-unit-distances/distinct-distances-from.md).
- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md).

## Proof depends on

- [A point-balanced partition for spheres](solymosi-vu-sphere-partition.md).
- [The elementary pinned distinct-distances bound](elementary-pinned-distances.md).

## Expansion

The lower-dimensional term comes from the $m$ points in a hyperplane,
with the Euclidean metric restricted to that hyperplane. For the other
term, §4 uses the $n t$ spheres centered at the points of $A$, where
$t=t(A)$ and additional radii with no points of $A$ are used if a center
has fewer than $t$ distances. The $r$ cells of Lemma 3.5 contain only
$O_d(n^2/r)$ unordered pairs of distinct points in the same cell. A
same-cell pair on a sphere is counted at most $m$ times over all spheres:
its possible centers lie on its perpendicular bisector hyperplane.

For one sphere $S$, with $s(S)$ the number of cells it meets, the
number of same-cell pairs on $S$ is at least $|A\cap S|-s(S)$. The total
of the first term is $n(n-1)$. Strong sphere–cell intersections contribute
at most $C_d n t r^{(d-1)/d}$ for a constant $C_d$ depending only on $d$.
If a sphere at a fixed center meets a cell weakly, the cell lies in the
closed ball or outside the open ball. Thus at most two spheres at that
center meet that cell weakly, as in (29), giving at most $2nr$ weak
intersections altogether. The same-cell pair count is therefore at least

$$
\frac{n(n-1)-C_d n t r^{(d-1)/d}-2nr}{m}.
$$

Section 4 takes $r$ of order $(n/t)^{d/(d-1)}$ with a sufficiently small
constant. The elementary bound on $t$ controls the $2nr$ term, and
comparison with $O_d(n^2/r)$ forces $t\ge c_d n/m^{(d-1)/d}$.
For formalization, separate the geometric facts about the metric on the
slice and the equidistant locus from the estimates for the sphere–cell
count. In particular, the bisector is a hyperplane only for a pair of
**distinct** points.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §2, pp. 115–116, especially Theorem 2.1, (5), p. 116, and §4, pp. 119–122, including (23) for the upper count and (25)–(34) for the lower count and choice of $r$.
