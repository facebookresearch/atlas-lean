# The frame of a bending arc

Let $r$ have unit speed and $\kappa>0$. Write $T=r'$, $N=T'/\kappa$ and $B=T\times N$. The plane spanned by $T$ and $N$ at $r(s)$ is the osculating plane; the osculating circle in this plane has radius $1/\kappa$ and centre $r+N/\kappa$. The circle agrees with the curve to second order when both use the same initial tangent and arclength parameter.

With the signed torsion $\tau=\langle N',B\rangle$, the Frenet equations are $T'=\kappa N$, $N'=-\kappa T+\tau B$ and $B'=-\tau N$. With an arbitrary regular parameter and $r'\times r''\ne0$, this convention gives $\tau=\langle r'\times r'',r^{(3)}\rangle/\|r'\times r''\|^2$. On a connected arc of positive curvature, zero torsion throughout characterises a planar arc.

At a point of positive curvature, the osculating plane is characterised by second-order contact: the distance to it from $r(s+h)$ is $o(h^2)$, and no other plane through $r(s)$ has that property. The Frenet normal and binormal defined above need not exist when curvature vanishes.

## Expansion

Separate the frame and its sign convention, second-order contact, and the planarity test. Use the moment curve as an exercise in applying the formulas rather than as a separate formula on the graph.

## Depends on

- [Bending vector and spherical tangent](bending.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§5A–C, pp. 47–50 (the frame and torsion convention; Exs. 5.3–5.6 pose applications).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.2, pp. 302–305 (frame and contact circle) and p. 307, Example (1) (zero torsion). Paulin's equation (35) uses $B'=T_c N$, so his $T_c$ is $-\tau$ in the convention above; the determinant formula on p. 305 has the corresponding minus sign.
