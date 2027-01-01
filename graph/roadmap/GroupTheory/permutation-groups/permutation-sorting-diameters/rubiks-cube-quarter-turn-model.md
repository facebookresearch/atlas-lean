# Quarter-turn model of the generalized Rubik’s cube

For an integer $n\ge 2$, the quarter-turn cube has cubie positions in $\{0,\ldots,n-1\}^3$. Its exterior facelet positions are the cubie squares on the six outer faces. A legal turn rotates all cubies with a specified value of one coordinate by $90^\circ$ in either direction about the perpendicular axis through the center of that slice, carrying their facelets with them.

A coloring assigns one of six colors to each exterior facelet position. Fix a bijection between the outer faces and the colors. The solved coloring gives each facelet the color assigned to its face, and a coloring is reachable if some finite sequence of legal turns takes the solved coloring to it.

The cubie cluster of a boundary position is the set of positions to which a cubie starting there can be carried by finite sequences of legal turns. An exterior facelet position belongs to a cluster if its cubie position belongs to that cluster.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, and A. Winslow, Algorithms for Solving Rubik’s Cubes, Algorithms — ESA 2011, LNCS 6942 (2011), doi:10.1007/978-3-642-23719-5_58; arXiv:1106.5736v1, Section 2, pp. 3–4, and Section 4, p. 12.
