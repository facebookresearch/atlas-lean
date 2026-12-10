# A good blue quadrangle with two red diagonals has at least two good corners

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles on a unit sphere, with $|A|\ge 3$. Suppose the points on exactly two circles of $A\cup B$ are precisely the intersections of pairs of distinct red circles. Assign each circle $s$ a positive real weight $W(s)$, with $W(s)=1/2$ for red circles and with the weights of all incident circles summing to $1$ at every intersection point of $A\cup B$.

Let $d$ be a face with four boundary edges in the blue arrangement and exactly two red diagonals. A red diagonal is an arc of a red great circle joining two vertices of $d$ through its interior. A corner is good if it lies on a red circle and at least three blue circles. If $d$ has a good corner, it has at least two good corners.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md), for red diagonals and good crossings.

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)
- [Three half-weight corner sums force the fourth side-weight sum](three-half-weight-corners.md)

## Expansion

Derived here, not stated by the cited sources: justify why the two red diagonals shown in Fig. 6 cover the four corners. Step 1 gives one diagonal per red circle crossing the face, with endpoints at blue vertices. Choose for each blue circle the closed hemisphere containing $d$. If the closure of $d$ contained an antipodal pair, both points would lie on every blue circle, and the faces would be digons. Thus two adjacent corners determine the blue great circle containing their side, so a red diagonal cannot join them. The two red diagonals cannot share a corner, since a red–red intersection on a blue circle would not be ordinary. Consequently the two red diagonals use the two pairs of opposite corners, and each corner lies on exactly one red circle.

Claim 6 then compares the four corner sums. If only $x$ is good, the other three corners each lie on exactly two blue circles and one red circle. Label the side circles $s_1,s_2,s_3,s_4$ in cyclic order so $s_1$ and $s_4$ meet at $x$. The weight rule gives $W(s_1)+W(s_2)=W(s_2)+W(s_3)=W(s_3)+W(s_4)=1/2$, forcing $W(s_1)+W(s_4)=1/2$. But a third blue circle $s_0$ at $x$, distinct from $s_1$ and $s_4$, gives $W(s_1)+W(s_4)\le 1/2-W(s_0)<1/2$, even if further blue circles pass through $x$.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 and start of §2 (p. 6), §2 (p. 7, face sizes), Step 1 (pp. 9–10, red diagonals), and Claim 6 and Fig. 6 (p. 10, good crossings and the corner sums).
