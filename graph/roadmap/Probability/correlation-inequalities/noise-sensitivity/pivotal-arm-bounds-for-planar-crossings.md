# Arm bounds for pivotal coordinates of planar crossings

Fix $a,b>0$. Consider the open left-to-right crossing of $R(\lfloor an\rfloor,\lfloor bn\rfloor)$ in critical square-lattice bond percolation, or of the hexagons intersecting $[0,an]\times[0,bn]$ in critical triangular-lattice site percolation. The influence $I_x$ of a site or bond $x$ is its probability of being pivotal. An interior pivotal coordinate at distance $d$ from the boundary requires four alternating arms from its neighborhood to distance $d$. Thus the four-arm probability bounds the influence from above; an unrestricted four-arm event does not by itself make $x$ pivotal for the specified rectangle crossing.

More precisely, let $d$ be the distance from $x$ to the nearest side and let $s$ be the distance from its closest point on that side to the nearer corner on the side. Write $\alpha_4$ for the full-plane alternating four-arm probability, $\alpha_3^+$ for the mixed three-arm probability in a half-plane (two arms of one color and one of the other), and $\alpha_2^{++}$ for the mixed two-arm probability in a quarter-plane. In the bond model a closed arm uses dual bonds crossing closed primal bonds. Then the pivotal probability is bounded by

$$
I_x\le C\,\alpha_4(1,d)\,\alpha_3^+(2d,s)\,\alpha_2^{++}(2s,n).
$$

Use lattice-scale rounding at a side or corner, take a factor to be $1$ if its annulus is empty, and allow constants to depend on the aspect ratio. The first scale is measured from $x$, the second from its closest point on the side, and the third from that corner.

## Depends on

- [Pivotal coordinate for an event](../harris-fkg-bk/russo-s-formula-and-pivotal-coordinates/is-pivotal.md).
- [Influence on an indicator is the pivotal probability](../../../Combinatorics/boolean-functions/osss-inequality-for-decision-trees/infl-indicator-eq-pivotal.md).
- [Left–right crossing event of a rectangle at the origin](../../percolation/crossings/rectangle-crossings-on-the-square-lattice/horizontal-crossing-event.md).
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md).
- [Critical site percolation on the triangular lattice and exploration interface](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-triangular-lattice.md).

## Proof

Opening a pivotal coordinate gives an open crossing through it, while closing it gives a transverse closed crossing through it (through the dual bond in the bond model). The arms from these crossings must reach the prescribed sides. Restrict to the full-plane annulus around $x$, the half-annulus along the nearest side, and the quarter-annulus at the corner. These give the required four, three, and two arms, respectively, on disjoint sets of coordinates, so the probabilities of the necessary events multiply.

## Expansion

State the existence of a transverse closed dual crossing when there is no open left–right crossing in the square-lattice rectangle, including the dual boundary conventions. The [separation result](../../percolation/crossings/box-crossing-property-for-positively-associated/the-left-reach-set-of-a-square-and-the-separatio/bcd-separation.md) does not supply that existence step. State the corresponding open/closed crossing alternative for the hexagonal site domain. Then isolate the restrictions of the crossing paths to the three annuli, including when a side or corner lies within one lattice step.

## Sources

- C. Garban and J. E. Steif, [*Noise Sensitivity of Boolean Functions and Percolation*](https://doi.org/10.1017/CBO9781139924160), Cambridge University Press (2015), [authors' text](https://www.math.chalmers.se/~steif/book.pdf), Chapter VI §§1.1–1.3 (the three disjoint regions) and §2.1, (VI.5) (bond case).
