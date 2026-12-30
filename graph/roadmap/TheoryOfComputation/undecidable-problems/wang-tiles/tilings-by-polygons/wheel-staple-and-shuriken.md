# The wheel, the staple and the shuriken built from signed free Wang tiles

Three polygons built from finitely many signed free Wang tiles: a regular polygon whose sides carry the glues of all the
tiles in binary, a star-shaped polygon with notched concave sides, and a small polygon that fills the gaps between them.

Let $T$ be a finite collection of [signed free Wang tiles](signed-free-wang-tiles.md), enlarged if necessary by copies of
its tiles so that its number $n$ of tiles is odd and at least $5$; copies do not change whether the tiles tile the plane.
Number the tiles $1, \dots, n$ and write $n_i, e_i, s_i, w_i$ for the signed glues that tile $i$ carries on its four sides
(north, east, south, west). Relabel the at most $4n$ glue values occurring in $T$ as natural numbers below $4n$, and let
$m$ be the least integer with $4n \le 2^m$. Put

$$
\varepsilon = \frac{\pi}{16}, \qquad \alpha = \frac{\pi}{2} - 2\varepsilon = \frac{3\pi}{8}, \qquad \beta = \frac{\pi}{2} - \varepsilon = \frac{7\pi}{16}.
$$

*Codes.* The code of a positive glue of value $g$ is the bit string $00\,b_1 \cdots b_m\,01$, where $b_1 \cdots b_m$ is the
binary expansion of $g$ with $m$ digits; the code of a negative glue of value $g$ is the reverse of that string. Every code
has $m + 4$ bits.

*Tweedles.* A tweedledee (for the bit $0$) and a tweedledum (for the bit $1$) are zig-zag paths with seven edges, of lengths
$L, 1, 1, M, 1, 1, L$ in order, where $L = 2 - \sin\beta + \cos\alpha$ and $M = 2(\sin\alpha + \cos\beta)$, and six
vertices, symmetric under a half-turn; both start and end on a line and advance by $4$ along it. At their six vertices,
listed in the clockwise direction of the wheel, the numbers $\alpha, \beta, \beta, \beta, \beta, \alpha$, in order, are: for a tweedledee, the defect of a reflex vertex,
the interior angles of two convex vertices, the defects of two reflex vertices and the interior angle of a convex vertex;
for a tweedledum, the opposite pattern. Here the defect of a reflex vertex is $2\pi$ minus its interior angle.

*Wheel.* Take a regular $4n$-gon with sides numbered $1, \dots, 4n$ clockwise. For $1 \le i \le n$, side $i$ carries the
code of $n_i$, side $n + i$ that of $e_i$, side $2n + i$ that of $s_i$ and side $3n + i$ that of $w_i$. Replace each side
by a segment of length $n$, then the tweedles of the bits of its code in clockwise order, then a segment of length $n$. The
resulting polygon is the *wheel*; its $4n$ *corners* have interior angle $\pi(1 - \frac{1}{2n})$.

*Shuriken.* The *shuriken* is the polygon bounded by four concave chains, each of $n - 1$ sides, joined at four convex
*tips* of interior angle $\pi/n$; inside a chain, consecutive sides meet at reflex *anticorners* of defect
$\pi(1 - \frac{1}{2n})$, and every side has the length of a side of the wheel's $4n$-gon. Each side is replaced by a segment of
length $n$, then $m + 4$ *notches*, then a segment of length $n$; a notch is a path, symmetric under the reflection in its
axis, with a convex vertex of angle $\alpha$, reflex vertices of defects $\beta, 2\beta, \beta$ and a convex vertex of angle
$\alpha$, in this order, into which a tweedle of either kind fits.

*Staple.* The *staple* is the polygon that fills the region a tweedle leaves inside a notch; its vertices are four convex
ones of angle $\beta$ and a single reflex one of defect $2\alpha$.

## Depends on

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

None.

## Expansion

A good expansion links a page, from a source that specifies them, giving the edge lengths of the staple and of the
shuriken's notches, which the source fixes through its figures and its implementation of the construction.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Section 3.1 with Figures 2 to 5 (pp. 39:4–39:6), Table 1 (Section 3.2, p. 39:7) and Section 3.3 (pp. 39:7–39:8). The value of $m$, for the source's $b = O(\log n)$ bits (p. 39:5), and the count of $m + 4$ tweedles and notches on each side, one for each bit of a code, are this page's reading, since the source fixes no further encoding.
