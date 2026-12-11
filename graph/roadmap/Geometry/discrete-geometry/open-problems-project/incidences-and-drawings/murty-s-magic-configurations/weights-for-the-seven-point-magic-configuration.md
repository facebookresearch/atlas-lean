# Weights for the seven-point magic configuration

Take the vertices $A=(0,0)$, $B=(2,0)$, $C=(0,2)$ of a triangle and its centroid $G=(2/3,2/3)$. Let $X=(1,0)$, $Y=(0,1)$, $Z=(1,1)$ be the midpoints of $AB$, $AC$, $BC$, respectively. On this seven-point set, assigning weight $1/4$ to each of $A,B,C,G$ and $1/2$ to each of $X,Y,Z$ gives a magic weighting.

## Depends on

- [Magic configurations of weighted planar points](magic-configurations-of-weighted-planar-points.md)

## Proof depends on

The verification uses only affine-line incidence in the displayed coordinates.

## Remarks

The corners $A,B,C,G$ form a complete quadrangle: no three of them are collinear. Its opposite pairs of sides meet at $X=AB\cap CG$, $Y=AC\cap BG$, and $Z=AG\cap BC$, where the sides are taken as full lines. The six side lines contain exactly the triples $ABX$, $CGX$, $ACY$, $BGY$, $AGZ$, and $BCZ$. The three midpoint lines contain exactly the pairs $XY$, $XZ$, and $YZ$; in particular, the three diagonal points are not collinear. The triples account for eighteen unordered pairs and the remaining three pairs are the midpoint pairs, so these are all nine determined lines. The sums are $1/4+1/4+1/2=1$ and $1/2+1/2=1$, respectively.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Fig. 1, p. 4.
- [The Open Problems Project, problem 65](https://topp.openproblem.net/p65), Statement and Fig. 1 (the weights there have common sum $4$).
