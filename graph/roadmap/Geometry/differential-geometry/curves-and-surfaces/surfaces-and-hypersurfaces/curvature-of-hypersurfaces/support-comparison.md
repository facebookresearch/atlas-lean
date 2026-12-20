# Comparing the bending of sheets in one-sided contact

Two sheets that touch from one side can be compared before their principal axes have been found. The comparison is between quadratic forms on the **same** tangent plane. Separate lists of eigenvalues omit the relative position of those axes.

## Expansion

- If two smooth embedded surface patches meet at an interior point and one stays locally in one closed side of the other, their tangent planes coincide there. In orthonormal coordinates over that plane with the same upward normal, local one-sided support is exactly an ordering of their heights near the point.
- For heights $f\ge g$ with equality and zero slopes at the origin, $D^2(f-g)(0)$ is positive semidefinite. With $S=-dN$ and the upward normal this gives $\langle S_fv,v\rangle\ge\langle S_gv,v\rangle$ for every tangent $v$.
- Taking minima and maxima compares both ordered eigenvalues in the same direction, hence also their sums. If the smaller principal curvature of $g$ is nonnegative then $K_f\ge K_g$; without a sign condition the determinant comparison does not follow.
- The converse from ordered eigenvalues fails even with strict inequalities: the tangent quadratic graphs with Hessians $\operatorname{diag}(4,2)$ and $\operatorname{diag}(1,3)$ have strictly ordered minima and maxima but their height difference takes both signs arbitrarily close to the origin.
- If both principal curvatures are positive relative to the upward normal at a point, the height graph is strictly convex on a sufficiently small convex coordinate disc; its tangent plane meets it there only at the contact point. Conversely, supporting tangent planes of a smooth convex body imply nonnegative Gaussian curvature on its boundary, without strict convexity.
- A nonempty compact smooth embedded surface without boundary contained in a closed ball of radius $R>0$ has a point with $K\ge R^{-2}$. In particular every such compact surface has an elliptic point; strict inequality against the specified ball bound is not guaranteed.
- The same lower bound on the maximum of $K$ holds for a nonempty compact smooth embedded surface without boundary in a solid circular cylinder of radius $R>0$. Compactness here is a hypothesis on the surface, not on its enclosing cylinder.
- For a smooth boundaryless surface with $K>0$ throughout, each connected component of its intersection with a plane is an isolated point of contact or a transverse regular plane curve with nowhere-zero curvature. With a consistent orientation on a curve component its signed curvature has constant sign.

## Depends on

- [Second-order contact and principal values](quadratic-contact.md)
- [Normal curvature of a surface curve](normal-sections.md)

## Proof depends on

- [The Hessian at a local minimum](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/is-local-min-hessian-quadratic-nonneg.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=104), §§12A–C, items 12.1–7 and 12.9–10, pp. 104–107; §13B, p. 111 (closed saddle surfaces); hints pp. 196–197. The height order fixes the sign throughout; the bounds at radius $R$ are rescalings of the unit-radius exercises.
