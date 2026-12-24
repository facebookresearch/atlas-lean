# Energy of the RFIM comparison configuration

Fix the rectangle $\Lambda\subset\mathbb Z^3$ and fields $\xi$ in Imbrie's construction.
For $U\subseteq\Lambda$, let $M_{<}^+(U)$ consist of the locally favored $(+)$ external
contours maximal among those whose enclosed volumes are proper subsets of $U$.
Define the comparison configuration $\tau$ by

$$
\tau_i=\begin{cases}
s_{V(\alpha)}^+(i), & i\in V(\alpha)\text{ for some }\alpha\in M_{<}^+(U),\\
+1, & \text{otherwise}.
\end{cases}
$$

Here $s_{V(\alpha)}^+$ is the ground state with plus exterior spins in the volume enclosed
by $\alpha$. The energy of $\tau$ under the plus boundary condition is

$$
H_U^+(\tau)=E^+(U)-\frac12\sum_{i\in U}\xi_i,
$$

where $E^+(U)$ is the sum of the normalized minima over those maximal proper volumes.

## Depends on

- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)
- [Energy increment of an RFIM external contour](imbrie-contour-energy-increment.md)

## Proof depends on

- [Nesting of locally favored RFIM contours](imbrie-nesting-of-favored-contours.md)

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, (2.5) and the maximality conventions, p. 152, Lemma 2.1, p. 153; §3, (3.1)–(3.2) and Proposition 3.1, including (3.5), pp. 156–157.
