# Seven rectangles of equal area and distinct perimeters tile a square

Put $s=\sqrt{19}$ and consider the square $[0,210]\times[0,210]$. The following seven closed rectangles have pairwise disjoint interiors, and their union is the square.

| Tile | Horizontal side | Vertical side | Half of the perimeter |
|---|---|---|---|
| $T_1$ | $[0,\,112-14s]$ | $[0,\,80+10s]$ | $192-4s$ |
| $T_2$ | $[0,\,126]$ | $[80+10s,\,130+10s]$ | $176$ |
| $T_3$ | $[0,\,112+14s]$ | $[130+10s,\,210]$ | $192+4s$ |
| $T_4$ | $[112-14s,\,210]$ | $[0,\,105-15s]$ | $203-s$ |
| $T_5$ | $[112-14s,\,126]$ | $[105-15s,\,80+10s]$ | $39s-11$ |
| $T_6$ | $[126,\,112+14s]$ | $[105-15s,\,130+10s]$ | $39s+11$ |
| $T_7$ | $[112+14s,\,210]$ | $[105-15s,\,210]$ | $203+s$ |

Each tile has area $6300=210^2/7$, and the seven perimeters are pairwise distinct.

So the [question for real side lengths](real-side-lengths.md) has a positive answer, and the outer rectangle can even be a square. The horizontal side of $T_1$ is irrational and that of $T_2$ is rational, so no scaled copy of this tiling has only rational side lengths, and the tiling does not decide the [conjecture for rational side lengths](rational-side-lengths.md).

## Depends on

- [Rectangles of a given area in the plane](../../../part-04/monochromatic-rectangles-of-every-area/is-rectangle-of-area.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Rational roots of a monic integer quadratic are integers](../../../../../Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/monic-integer-quadratic-rational-roots.md), for the irrationality of $\sqrt{19}$

## Expansion

Compare the tiling with the article by Blanche Descartes cited below, and cite the exact place there. A good expansion separates the tiling of the square from the computation of the areas and perimeters.

## Sources

- Blanche Descartes, *Division of a square into rectangles*, Eureka 34 (1971), 31–35 (not read; unverified), for a division of a square into seven rectangles of equal area and different shapes.
- The coordinates above and the proof are derived here.
