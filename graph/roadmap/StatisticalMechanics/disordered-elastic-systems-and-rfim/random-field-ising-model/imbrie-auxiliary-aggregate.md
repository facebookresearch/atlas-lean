# Auxiliary aggregates for the RFIM contour comparison

Fix Imbrie’s large rectangle in $\mathbb Z^3$, the fields $\xi$ and the parameter $N_0$
used to assemble external contours. For each dyadic aggregate of energy increments define

$$
\delta r_{k,a,w,v,x}(\xi)=r_{k,a,w,v,x}(\xi)-r_{k,a,w,v,x}(-\xi),
$$

where $-\xi$ reverses the fields. For an external contour $\gamma$ not favored $(+)$ set
$c_\gamma(\xi)=0$. For one favored $(+)$ put

$$
c_\gamma(\xi)=|\gamma|+\sum_{i\in V(\gamma)}\xi_i
-\sum_{k,a,w,v,x}^{*}\delta r_{k,a,w,v,x}(\xi).
$$

The star restricts the indices to

$$
w<2^{3(N(\gamma)-N_0)},\qquad k\leq k(\gamma),\qquad
|B_{k,x}\setminus V(\gamma)|<w.
$$

To define $c_{k,a,w,v,x}$ use the same class as for $r_{k,a,w,v,x}$: the external contours
assigned to $B_{k,x}$ with area in $[a,2a)$ and volume size in $[w,2w)$. If the number of
favored $(+)$ contours in that class lies in $[v,2v)$, sum $c_\gamma$ over the whole class;
otherwise set the aggregate to zero.

## Depends on

- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)
- [Energy increment of an RFIM external contour](imbrie-contour-energy-increment.md)
- [Dyadic aggregates of RFIM contour increments](imbrie-dyadic-contour-aggregate.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, (2.2)–(2.3), pp. 150–151; §3, (3.13)–(3.16), including the restrictions at the top of p. 159, pp. 158–159.
