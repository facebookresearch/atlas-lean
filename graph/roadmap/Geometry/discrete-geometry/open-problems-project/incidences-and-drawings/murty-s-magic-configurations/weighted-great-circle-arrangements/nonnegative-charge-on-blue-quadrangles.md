# Nonnegative quadrangle charges after Step 2

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit sphere, with $|A|\ge 3$ and $|B|\ge 2$. Assume that the ordinary vertices of $A\cup B$ (points on exactly two circles of $A\cup B$) are exactly the intersections of pairs of distinct red circles. Each circle has positive weight, the weights of the circles through each vertex of $A\cup B$ sum to $1$, and the red weights are $1/2$. Use the blue arrangement, with no digon faces. A red diagonal of a blue face is an arc of a red circle crossing the interior of that face between two of its vertices. A $2$-quadrangle is a quadrangle with two red diagonals; it is good if it has a vertex on a red circle and at least three blue circles, and bad otherwise. Assume that every bad triangle (a triangle sharing an edge with a bad $2$-quadrangle) has exactly one such neighbour.

Start with charge $1$ on each blue quadrangle, and apply Step 1 of the blue discharging rule. In Step 2, each bad $2$-quadrangle takes $1/4$ from the face across each of its four edges. After Step 2, a quadrangle with one red diagonal or a good $2$-quadrangle has charge at least zero, and a bad $2$-quadrangle has charge exactly zero. A quadrangle $q$ with no red diagonals has charge $|E|/4$, where $E$ is the set of edges of $q$ not shared with bad $2$-quadrangles; it keeps that charge through Step 3.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Charges in the blue arrangement through Step 3](blue-arrangement-charge-transfers.md)

## Proof depends on

- [Step 1 charge bound for blue faces with red diagonals](blue-face-charge-bound-after-step-one.md)
- [Good two-diagonal blue quadrangles have at least two good corners](good-two-quadrangles-have-two-good-vertices.md) (Claim 6)

## Expansion

Derived here, not stated by the cited sources: To fill in the quadrangle cases of the check left to the reader after Step 2, isolate the boundary geometry behind Fig. 5b: a red diagonal of a quadrangle joins opposite corners, and a face sharing an edge with a bad $2$-quadrangle has no red diagonal at either end of that edge. Use this to bound the payments by quadrangle type: a quadrangle with no red diagonals can pay at most four quarters, and any quadrangle with a red diagonal cannot pay across any edge. In the bad case, account for the two half-unit endpoint payments on each diagonal in Step 1 and the four incoming quarters in Step 2. For the good case, use Claim 6 and count only the crossings that are bad.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 and §2 (p. 6, weighted arrangement; p. 7, Table 1; p. 9, Fig. 5b; pp. 10–11, Claim 6 and Steps 1–2, including the check after Step 2; pp. 11–12, the Step 3 rule and the exact charge $|E|/4$ at the start of Step 4).
