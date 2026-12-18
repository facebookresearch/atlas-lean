# Total Gaussian curvature of a graph with a level rim

Let $D$ be a bounded smooth Jordan domain in the plane. Let $f$ be smooth near its closure and constant on its boundary. Give the graph $S$ of $f$ over $\overline D$ its upward unit normal $N$, and traverse the plane rim with $D$ on the left. Write $s$ for plane arclength, $\kappa_0(s)$ for the signed curvature of that rim, and $\alpha(s)$ for the angle between $N$ there and the upward vertical. Then the **total Gaussian curvature** of the graph is

$$
\int_S K\,dA=\oint_{\partial D}\bigl(1-\cos\alpha(s)\bigr)\,\kappa_0(s)\,ds.
$$

Thus the normal inclination weights the signed turn of the boundary. The inclination need not be constant, and the rim need not be convex. The area element $dA$ is positive; it is $K$, not the area measure, that is integrated with its sign.

## Expansion

- **Specialize to constant inclination.** When the angle $\alpha$ is constant along the level rim, pull the weight $1-\cos\alpha$ out of the boundary integral and use the signed turn $2\pi$ to obtain $2\pi(1-\cos\alpha)$. If the tangent plane is horizontal everywhere along the rim, then $\alpha=0$ and the signed total Gaussian curvature is zero.

## Depends on

- [The second fundamental form of a regular level surface](../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Area on a smooth graph and integration of a signed scalar](../../smooth-embedded-surface-patches/unsigned-area.md)
- [Signed plane curvature from the turning tangent](../../../plane-and-space-curves/hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on


- [Signed turning of a simple oriented plane loop](../../../plane-and-space-curves/hopf-s-umlaufsatz/hopf-umlaufsatz.md)
- [Signed Gaussian curvature density in graph coordinates](graph-gaussian-curvature-density.md)
- [Signed geodesic curvature of a lifted plane rim](graph-rim-geodesic-curvature.md)
- [Gauss–Bonnet theorem for compact surfaces with boundary](../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/gauss-bonnet-with-boundary.md)

## Sources

- K. Deckelnick, H.-Ch. Grunau and M. Röger, [*Minimising a relaxed Willmore functional for graphs*](https://doi.org/10.4171/IFB/378), *Interfaces and Free Boundaries* **19** (2017), §2, [Remarks 1–2, pp. 117–119](https://content.ems.press/assets/public/full-texts/serials/ifb/19/1/14829/online/10.4171-ifb-378.pdf#page=9). The signed boundary-curvature formula on p. 118 applies with variable normal derivative. When the boundary height is constant it gives the pointwise comparison above; equation (16) gives Gauss–Bonnet for the graph.
- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [Proposition 6.5, p. 58](https://arxiv.org/pdf/2012.11814v7#page=58), for the signed turn of the plane rim; [Theorem 17.1 and Exercise 17.3, p. 140](https://arxiv.org/pdf/2012.11814v7#page=140), with the [hint on p. 202](https://arxiv.org/pdf/2012.11814v7#page=202), for disc Gauss–Bonnet and the fixed-angle case.
- F. Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26, [§8.4.2, pp. 330–331, graph example](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=331), for the upward normal and the local graph curvature.
