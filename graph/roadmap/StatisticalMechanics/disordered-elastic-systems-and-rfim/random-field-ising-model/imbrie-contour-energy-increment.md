# Energy increment of an RFIM external contour

Fix the fields $\xi_i$ and rectangle $\Lambda\subset\mathbb Z^3$ of the local ground-state
construction. For $U\subseteq\Lambda$ let

$$
H_{\min}^+(U)=\min_\sigma H_U^+(\sigma)+\frac12\sum_{i\in U}\xi_i,
\qquad
E^+(U)=\sum_{\alpha\in M_{<}^+(U)} H_{\min}^+(V(\alpha)).
$$

The minimum uses plus exterior spins. The comparison energy $E^+$ uses locally favored $(+)$
contours maximal among those whose volumes are **proper** subsets of $U$. For an external
contour $\gamma$ the increment is

$$
r_\gamma(\xi)=
\begin{cases}
H_{\min}^+(V(\gamma))-E^+(V(\gamma)),&\gamma\text{ favored }(+),\\
0,&\text{otherwise}.
\end{cases}
$$

## Depends on

- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, (2.5) and the two maximality conventions, p. 152; §3, (3.1)–(3.3), p. 156.
