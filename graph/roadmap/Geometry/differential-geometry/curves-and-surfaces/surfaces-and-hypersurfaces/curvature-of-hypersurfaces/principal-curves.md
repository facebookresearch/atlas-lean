# Following the two principal directions

Orthogonal axes of a quadratic contact graph give directions at a single point. When the principal values stay distinct, their lines also vary smoothly from point to point. A choice of signs for eigenvectors is only local and is not part of a curvature line.

## Expansion

- A regular curve $c$ on a smooth surface with local unit normal $N$ is a line of curvature exactly when $(N\circ c)'$ is everywhere a scalar multiple of $c'$: with $S=-dN$ that scalar is the negative of the principal curvature along the tangent.
- Near a point where $k_1<k_2$, the two eigenvalues are smooth and the eigenspaces form smooth line fields. For instance $(S-k_2 I)/(k_1-k_2)$ projects onto the first line. This construction singles out no line where the two values meet.
- The integral curves of these transverse fields give local curvature coordinates: through each nearby point there is one local leaf of each family, and the two coordinate velocities are perpendicular. No global curvature chart is asserted.
- If reflection in a plane preserves a surface and the surface meets the plane transversely along a regular arc, the arc is a curvature line: at a fixed point the reflection preserves the tangent quadratic form and separates the direction along the arc from its perpendicular in the tangent plane.
- Suppose two smooth surfaces with unit normals $N_1,N_2$ share a regular curve along which $\langle N_1,N_2\rangle$ is constant. The curve is principal on one if and only if it is principal on the other. This includes parallel normals: in that case $N_2=\pm N_1$ along the curve with constant sign.
- In particular a regular curve shared with a plane or round sphere at constant normal angle follows a principal direction on the other surface, since every tangent direction is principal on the plane or sphere.
- Suppose instead that **every** point of a smooth regular surface is umbilic. On a connected chart $X(u,v)$ with a chosen unit normal, write $S=\lambda I$, where $\lambda=\tfrac12\operatorname{tr} S$ is smooth. Commuting the mixed derivatives in $N_u=-\lambda X_u$ and $N_v=-\lambda X_v$ gives $\lambda_v X_u=\lambda_u X_v$. Independence of the two chart velocities forces both partial derivatives of $\lambda$ to vanish. Thus the signed value is constant on the chart, not just equal in the two directions at each point.
- Each connected component of a smooth embedded boundaryless surface in three-space that is everywhere umbilic is an **open subset** of one affine plane or one round sphere. In the zero case the normal is locally constant; otherwise $X+N/\lambda$ is locally constant and the radius is $1/|\lambda|$. Changing the local normal changes both signs, not the centre or the radius. Overlapping charts have the same supporting plane or sphere, and the local map into that model has full rank. No global normal or completeness is assumed; second countability gives at most countably many components.

## Depends on

- [Principal eigenlines and umbilics](quadratic-contact.md)
- [Space-curve velocity](../../plane-and-space-curves/f-ry-milnor-theorem/velocity.md)

## Proof depends on

- [Inverse function theorem in equal dimensions](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=336), Exercise E.93, p. 336, and solution pp. 359–360 (constancy of the common curvature and classification by connected component).

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=93), §10B, p. 93 (local coordinates, Exercise 10.1); §10D, Exercise 10.10, pp. 96–97; hints to 9.7, 10.1 and 10.10, p. 195. The projector formula is the simple-eigenvalue form of the local eigendirection construction.
