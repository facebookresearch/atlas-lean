# Rotation in the tangent and normal spaces

For a smooth contact motion write $E=T_{x(t)}M$, $F=T_{y(t)}S$ and $A=A(t)$, so $AE=F$. A motion can carry one plane onto the other while spinning a frame inside it. The derivative $\dot A$ tests for that spin: it differentiates the linear map, not a vector field to which the map is applied. On each of the tangent and normal bundles, the corresponding rotation defect vanishes exactly when the motion intertwines parallel transport on that bundle.

## Expansion


- Let $P_E,P_F$ be the orthogonal tangent projections. For a smooth tangent field $u$ along $x$, its induced covariant derivative is $D_Eu=P_E\dot u$. The defect in transporting the derivative is $D_F(Au)-A D_Eu=P_F\dot A u$, since $P_FA=AP_E$. No twist means $\dot A(E)\subset F^\perp$, equivalently that the defect vanishes for every tangent field.
- For a normal field use $D_{E^\perp}v=(1-P_E)\dot v$. No wobble means $\dot A(E^\perp)\subset F$, equivalently $D_{F^\perp}(Av)=A D_{E^\perp}v$ for every normal field. Thus ideal rolling requires three tests: matched contact velocities and vanishing of both rotation defects.
- In each bundle separately, vanishing of its defect is equivalent to carrying its parallel fields to parallel fields. In terms of its parallel isometries $U_x(t,s)$ and $U_y(t,s)$ (from time $s$ to $t$), the condition is $A(t)U_x(t,s)=U_y(t,s)A(s)$ on the corresponding fibre at $s$. Testing on a parallel basis suffices; it does not test the other bundle.
- The angular velocity $K=\dot A A^{-1}$ is skew-adjoint. On a surface in three-space the normal block of $K$ acts on a line, so it vanishes: every contact motion has no wobble. Writing $Kv=\omega\times v$, no twist is equivalent to $\omega\in F$ (including zero). Neither assertion requires a choice of normal along the entire surface.
- At stationary contact, rotating a tangent two-plane while fixing its orthogonal complement violates no twist wherever the angular speed is nonzero, without sliding or wobbling. If the normal dimension is at least two, rotating just a normal two-plane gives the reverse example: no sliding or twisting, but a nonzero normal rotation defect.
- [Normal parallel transport](tangent-and-normal-parallel-transport.md) supplies the parallel fields for the normal-bundle test. [Differentiating transport back to a fixed fibre](parallel-transport-fixed-fibre-derivative.md) recovers the covariant-derivative identity from the transport identity in either bundle. The three-dimensional axis criterion is a separate step, concerning the tangent block of $K$.

## Depends on

- [Contact paths and their orthogonal alignment](contact-velocities.md)
- [Covariant differentiation along a path](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Proof depends on

- [Existence and uniqueness for a globally Lipschitz ODE](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): the parallel-basis test uses a unique field through each initial vector **in the chosen bundle**. In a smooth local frame the tangent equation, or separately the normal equation, is linear. On compact time subintervals in the frame its coefficient is bounded and can be extended constantly beyond each end; uniqueness patches the solutions along the path.
- [Skewness of the spatial angular velocity](../../../../euclidean-geometry/isometries-and-symmetry/differentiating-rotations/angular-velocity-skew.md)
- [Dimension of an orthogonal complement](../../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)
- [Differentiating parallel transport back to a fixed fibre](parallel-transport-fixed-fibre-derivative.md)

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.1, Theorems 3.3–3.4 and the normal-bundle construction, pp. 133–141; §3.3.1, Examples 3.22–3.23, pp. 152–153; §3.3.3, Lemmas 3.29–3.30 and the three-dimensional interpretation, pp. 156–157.
