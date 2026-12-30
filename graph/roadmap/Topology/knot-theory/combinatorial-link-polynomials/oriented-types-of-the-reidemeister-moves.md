# Oriented types of the Reidemeister moves

Let $\Delta$ be a closed disk with smooth boundary. Consider pairs $(P,P')$ of [oriented local diagrams](replacing-an-oriented-local-diagram-in-a-disk.md) in $\Delta$ that agree at the boundary, of the following three kinds. The sign of a crossing is the one of an [oriented diagram](oriented-link-diagram-and-crossing-sign.md): it is positive if the under-strand crosses the over-strand from right to left.

- **R1.** $P$ is one arc without crossings, and $P'$ is one arc with exactly one crossing.
- **R2.** $P$ is two arcs without crossings. $P'$ is two arcs without self-crossings that cross each other in exactly two points, and the same arc passes over at both.
- **R3.** $P$ and $P'$ are three arcs $t,m,b$ without self-crossings. In both, any two of the arcs cross exactly once, $t$ passes over $m$ and $b$, and $m$ passes over $b$. The crossing of $m$ and $b$ lies on one side of $t$ in $P$ and on the other side in $P'$.

Then:

1. In a pair of kind R1 the part of the arc between the two passages through the crossing is a simple loop. The type of the pair is given by the sign of the crossing and by the direction, counterclockwise or clockwise, in which the loop is traversed. All $4$ combinations occur.
2. In a pair of kind R2 the two crossings have opposite signs. The type of the pair is given by the sides, left or right, on which the over-arc and the under-arc of $P$ have the region between the two arcs. All $4$ combinations occur. If the two sides are different, the arcs run in the same direction, and if they are equal, in opposite directions.
3. In a pair of kind R3 the crossing of each two of the arcs has the same sign in $P$ and in $P'$. The type of the pair is given by the signs of the crossings of $t$ with $m$, of $t$ with $b$ and of $m$ with $b$. All $8$ combinations occur.
4. The word *type* is justified as follows. Let $(P,P')$ and $(S,S')$ be two pairs of the same kind in disks $\Delta$ and $\Delta_1$. They have the same data in item 1, 2 or 3 if and only if, after an exchange of $S$ and $S'$ if necessary for the kind R3, there are orientation-preserving homeomorphisms $\varphi,\psi:\Delta\to\Delta_1$ that agree on $\partial\Delta$, such that $\varphi$ maps $P$ to $S$ and $\psi$ maps $P'$ to $S'$ with the orientations and the over/under markings.

So there are $4$ oriented types of the first Reidemeister move, $4$ of the second and $8$ of the third.

## Depends on

- [Replacing an oriented local diagram inside a disk](replacing-an-oriented-local-diagram-in-a-disk.md)
- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)

## Proof depends on

- [Jordan Curve](../../not-yet-classified/jordan-curve-separation.md), for the separation of the disk $\Delta$ by an arc into the regions on its two sides
- The theorem of Schoenflies: the closed region bounded by a simple closed curve in the plane is homeomorphic to a closed disk. A prescribed homeomorphism between the boundaries of two such regions then extends to the regions by parametrizing both by the closed disk and extending the induced map of circles radially. It is used for item 4.

## Expansion

- Give the theorem of Jordan and Schoenflies a page.
- Compare the $16$ types with the list of oriented moves in the article cited below.

## Related results

- [Crossing counts and writhe under Reidemeister moves](reidemeister-crossing-counts-and-writhe.md)

## Sources

- M. Polyak, *Minimal generating sets of Reidemeister moves*, Quantum Topology 1 (2010), no. 4, 399–411, [doi:10.4171/QT/10](https://doi.org/10.4171/QT/10) (not read; unverified): background, for the oriented versions of the three moves.
- The description of the types by the data in items 1 to 3 and the proofs are derived here.
