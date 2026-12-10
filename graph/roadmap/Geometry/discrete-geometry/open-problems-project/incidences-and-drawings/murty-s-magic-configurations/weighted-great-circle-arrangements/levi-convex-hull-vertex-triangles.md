# Triangles at infinity from an affine hull vertex

Let $\mathcal L$ be a finite set of at least three distinct lines in
$\mathbb{RP}^2$, not all through one point. For $L \in \mathcal L$, take $L$
as the line at infinity and let $V_L$ be the set of arrangement vertices in
the real affine plane $\mathbb{RP}^2 \setminus L$. Suppose $V_L$ is not
collinear, and let $v$ be a vertex of its convex hull. Write $j$ for the
number of lines of $\mathcal L$ through $v$. At least $j-1$ distinct
triangular faces of the projective arrangement have a boundary edge in $L$
and have $v$ as their only vertex outside $L$.

## Depends on

- [Cells of a real projective line arrangement](real-projective-line-arrangement-cells.md)
- [Projective completion of an affine plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-completion-of-an-affine-plane.md)
- [Convex hull of a finite planar point set](../../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Multiplicity of a point in a line arrangement](../../../../../../AlgebraicGeometry/varieties-and-projective-geometry/line-arrangements-in-the-projective-plane/multiplicity.md)

## Proof depends on

- [The convex hull of a finite set is compact](../../../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)
- [Strict separation of a point from a closed convex set](../../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Expansion

Felsner counts $j-1$ triangles determined by a hull vertex of multiplicity
$j$ together with the line at infinity.

Derived here, not stated by the cited sources: Use a supporting line through
$v$ with every other affine vertex strictly on one side, and choose it not
parallel to any arrangement line through $v$. On the empty side, take the
sectors between consecutive rays of the $j$ lines through $v$. Any line not
through $v$ that meets one of these sectors must cross a bounding ray,
creating another affine vertex there. A line with a direction strictly
between the rays would meet the sector arbitrarily far from $v$, so the
third edge on $L$ has no extra vertex in its interior. Each sector thus
closes to a triangular face.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (pp. 69–70) for nontriviality and the affine chart, and §5.4, proof of Proposition 5.13 (p. 79), for the $j-1$ triangles determined by $L$ and a hull vertex where $j$ lines meet.
