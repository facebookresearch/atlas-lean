# Dyadic aggregates of RFIM contour increments

Fix the rectangle $\Lambda\subset\mathbb Z^3$ and the site fields $\xi$. Take a scale $k$
and a center $x\in 2^k\mathbb Z^3$ for the box $B_{k,x}$. Let $a,w,v$ each be a power of two
with integer exponent. Let $D$ be the class of external contours $\gamma$ assigned to $B_{k,x}$ for which

$$
a\leq |\gamma|<2a,\qquad w\leq |V(\gamma)|<2w.
$$

Let $F$ be the set of those contours in this class that are favored $(+)$. Define

$$
r_{k,a,w,v,x}(\xi)=
\begin{cases}
\displaystyle\sum_{\gamma\in D} r_\gamma(\xi),& v\leq |F|<2v,\\
0,&\text{otherwise}.
\end{cases}
$$

Thus the multiplicity interval tests the number of locally favored contours, not the total
number of candidates in the box.

## Depends on

- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)
- [Energy increment of an RFIM external contour](imbrie-contour-energy-increment.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, pp. 150–152, box assignment; §3, (3.3), p. 156, and (3.13) with the dyadic convention after (3.14), p. 158.
