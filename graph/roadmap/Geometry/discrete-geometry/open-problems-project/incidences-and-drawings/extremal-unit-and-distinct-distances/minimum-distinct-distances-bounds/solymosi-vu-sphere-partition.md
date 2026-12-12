# A point-balanced partition for spheres

Fix an integer $d\ge 2$. There are positive constants $C_d,D_d$ depending
only on $d$ with the following property. Let $A\subset\mathbb R^d$ be a
set of $n\ge 1$ distinct points and let $\mathcal S$ be a set of $k\ge 1$
Euclidean spheres, each the boundary of a ball of positive radius in
$\mathbb R^d$. A sphere **strongly intersects** a set $P$ if $P$ meets the
sphere and contains both a point strictly inside and a point strictly
outside the ball.

If $r$ is an integer with $1\le r\le\min\{n,k\}$, there is a partition of
$\mathbb R^d$ into $r$ cells $P_1,\ldots,P_r$ such that, for every $i$,

$$
|A\cap P_i|\le C_d n/r,
\qquad
\#\{S\in\mathcal S:S\text{ strongly intersects }P_i\}
  \le D_d k/r^{1/d}.
$$

## Expansion

Lemma 3.5 on p. 119 prints the spherical partition for every ambient
dimension $d$ and every $1\le r\le k$. Its counting of **strong**
intersections does not bound all intersections:
a cell can meet many spheres without containing points on both sides of
each. Section 3 invokes the sphere cutting result discussed by Matoušek;
separate that cutting from the refinement to balance the point counts,
which Solymosi–Vu give for hyperplanes in the proof of Lemma 3.3.

Derived here, not stated by the cited sources: the page keeps $d\ge 2$
to cover positive-dimensional spheres. The printed point bound $C_dn/r$
cannot hold uniformly for $r>C_dn$: some cell contains a point of $A$,
but the bound would be less than one. Restricting to $r\le n$ avoids this
obstruction and suffices for §4. The choice there satisfies
$2nr\le n^2/6$ (p. 122), so $r\le n/12$.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §3, Lemma 3.3, Definition 3.4 and Lemma 3.5, p. 119, and §4, choice of $r$, pp. 121–122.
- J. Matoušek, [*Lectures on Discrete Geometry*](https://doi.org/10.1007/978-1-4613-0039-7), Springer, 2002, §6.5, p. 163, the paragraph on optimal cuttings for spheres.
