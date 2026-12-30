# Triangular pressure under a wall footing in partial contact

Model a unit strip of a rigid wall with a flat rectangular footing of width $B>0$. Assume the geometry and loading are uniform along the wall and neglect end effects. Forces and moments are per unit length of wall.

Take as data the effective normal force $N>0$ and its line of action. The latter lies between the middle third and the toe, strictly inside the base. Write $e$ for its signed eccentricity from the center, with the sign set by the choice of transverse axis. Thus

$$
B/6<|e|<B/2,\qquad d=B/2-|e|
$$

where $d$ is its distance from the toe. Measure $x$ from the toe toward the heel. Assume the interface carries compression but no tension. The **triangular pressure model** uses a width $0<b<B$ and a toe pressure $P>0$. The effective contact pressure on the base is

$$
q(x)=
\begin{cases}
P(1-x/b), & 0\le x\le b,\\
0, & b<x\le B.
\end{cases}
$$

The pair $(b,P)$ is in equilibrium for these data if the area under the pressure diagram is $N$ and its centroid is at $d$. In terms of force and moment about the toe, these conditions are

$$
\int_0^b q(x)\,dx=N,\qquad \int_0^b x q(x)\,dx=Nd.
$$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with length measure for the force and moment integrals from $0$ to $b$.

## Proof depends on

## Sources

- U.S. Army Corps of Engineers, [*Retaining and Flood Walls*](https://www.publications.usace.army.mil/portals/76/publications/engineermanuals/em_1110-2-2502.pdf), EM 1110-2-2502, 29 September 1989, §3-9a–b, pp. 3-9 and 3-11, and Glossary, Kern, for equilibrium, the effective normal resultant at the centroid, linear pressure, the middle third and the triangular pressure diagram with compression from the toe.
- Related reading only: U.S. Army Corps of Engineers, [*Stability Analysis of Concrete Structures*](https://www.publications.usace.army.mil/Portals/76/Publications/EngineerManuals/EM_1110-2-2100.pdf), EM 1110-2-2100, 1 December 2005 (not read; unverified).
