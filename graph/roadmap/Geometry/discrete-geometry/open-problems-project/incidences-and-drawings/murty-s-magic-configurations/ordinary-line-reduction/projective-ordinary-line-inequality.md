# Ordinary-line inequality in the real projective plane

Let $P$ be a finite set of $n$ points in the real projective plane, not all on a single line. For each $i\ge2$, let $t_i$ be the number of projective lines containing exactly $i$ points of $P$; in particular $t_2$ counts its ordinary lines. Then

$$
t_2\ge 3+\sum_{i\ge4}(i-3)t_i.
$$

## Depends on

- [The projective plane over a field](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-plane-over-a-field.md), with the field of real numbers.

## Proof depends on

- [Double vertices of a non-pencil projective line arrangement](double-vertices-in-projective-line-arrangements.md)

## Expansion

In the real projective plane, the point $[a:b:c]$ is dual to the line $ax+by+cz=0$, and that line is dual to $[a:b:c]$. Incidence is preserved under the interchange because the dot product is symmetric. The $n$ points of $P$ therefore give $n$ distinct projective lines in the same real projective plane. They do not all pass through one point, because $P$ is not collinear. The lines determined by pairs of points of $P$ correspond bijectively to the intersection vertices of the dual arrangement. A line containing exactly $i$ points of $P$ corresponds to a vertex where exactly $i$ dual lines meet, so $t_i=V_{2i}$ in the notation of (4.4). Substitute these counts into (4.4) and discard the nonnegative face contribution to obtain (4.5). Kelly and Moser immediately infer Dirac's bound $t_2\ge3$.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §1 (p. 210), the hypotheses, definition and attribution to Dirac, and §4 (pp. 214–215), the dual arrangement, (4.4)–(4.5), and the sentence after (4.5).
- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (p. 71), point–line duality and preservation of incidence and collinearity/concurrency.
- B. Green and T. Tao, [*On sets defining few ordinary lines*](https://doi.org/10.1007/s00454-013-9518-9), Discrete Comput. Geom. 50 (2013), 409–468, §1, “Projective geometry” (p. 413), for the coordinate duality, and §3 (pp. 426–427), the calculation (3.1)–(3.5) and the bound following (3.5), which they call Melchior's inequality.
