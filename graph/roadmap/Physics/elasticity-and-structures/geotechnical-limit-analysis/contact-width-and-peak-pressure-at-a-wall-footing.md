# Contact width and peak pressure at a wall footing

Consider the triangular pressure model for a rigid wall footing of width $B>0$. Let $N>0$ be the effective normal force per unit wall length. Its line of action is displaced toward the toe from the center by $|e|$, where $e$ is the signed eccentricity and $B/6<|e|<B/2$.

There is exactly one equilibrium pair consisting of a compression width $0<b<B$ and a maximum pressure $P>0$. It is given by

$$
b=3(B/2-|e|),\qquad P=\frac{2N}{b}.
$$

The pressure decreases linearly from $P$ at the toe to zero at distance $b$ and vanishes over the rest of the base.

## Depends on

- [Triangular pressure under a wall footing in partial contact](triangular-pressure-under-a-wall-footing.md) for the support, sign convention and both equilibrium equations.

## Proof depends on

- [Resultant of a triangular pressure diagram](resultant-of-a-triangular-pressure-diagram.md) for the force and first moment on the compressed interval.

## Related results

- [Kern rule for eccentrically loaded footings](../kern-condition-iff.md) tests the edge pressures under full contact.
- [The full-contact criterion for a rigid footing on a Winkler foundation](../rigid-footing-on-a-winkler-foundation/footing-pressure-nonneg-iff.md) concerns an affine pressure over the entire base, without a cutoff.

## Expansion

With the two integrals given on their own page, what is left is to solve the two equilibrium equations for $b$ and $P$ and to check that the solution satisfies $0<b<B$ and $P>0$ exactly because $B/6<|e|<B/2$. The load resultant here is given. Determining uplift and its effect on the resultant requires a separate model. The pressure calculation does not give a bearing capacity; see [Bearing capacity by limit analysis](bearing-capacity-by-limit-analysis.md).

## Sources

The equilibrium solution above is derived here from the triangular pressure model.

- U.S. Army Corps of Engineers, [*Retaining and Flood Walls*](https://www.publications.usace.army.mil/portals/76/publications/engineermanuals/em_1110-2-2502.pdf), EM 1110-2-2502, 29 September 1989, §3-9a–b, pp. 3-9 and 3-11, and Glossary, Kern, for equilibrium, the middle third and the triangular pressure diagram with compression from the toe.
- Related reading only: U.S. Army Corps of Engineers, [*Stability Analysis of Concrete Structures*](https://www.publications.usace.army.mil/Portals/76/Publications/EngineerManuals/EM_1110-2-2100.pdf), EM 1110-2-2100, 1 December 2005 (not read; unverified).
- Background on footings: J. E. Bowles, *Foundation Analysis and Design*, 5th edition, McGraw-Hill, 1996, Chapter 4 (not read; unverified).
