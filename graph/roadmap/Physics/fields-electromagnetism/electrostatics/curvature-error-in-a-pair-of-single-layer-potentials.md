# Transporting charge or copying density in a double-layer limit

Let $\Sigma$ be the smooth compact boundary of a bounded region in $\mathbb R^3$, $n$ its outward unit normal and $g$ a continuous real surface density. Use the Coulomb kernel $K(x,y)=1/(4\pi|x-y|)$. For small positive $\varepsilon$, identify the outer parallel surface with $\Sigma$ by $F_\varepsilon(y)=y+\varepsilon n(y)$ and let $J_\varepsilon$ be its positive area Jacobian. Put charge density $-g/\varepsilon$ on $\Sigma$. There are two distinct limits for the combined potential, according to the density put on the outer surface at $F_\varepsilon(y)$:

- For $g(y)/(\varepsilon J_\varepsilon(y))$, the limit is the dipole potential $D_g(x)=\int_\Sigma g(y)\,n(y)\cdot\nabla_y K(x,y)\,dS(y)$.
- For $g(y)/\varepsilon$, the limit is $D_g(x)+\int_\Sigma K(x,y)g(y)H(y)\,dS(y)$, with $H=\operatorname{tr}(dn|_{T\Sigma})$. Thus $H=2/R$ on the outward sphere of radius $R$; no division by two is included.

Both limits hold in every $C^k$ norm on compact subsets disjoint from $\Sigma$, with error $O(\varepsilon)$ for each fixed compact set and $k$. In particular, for $g=1$ on a sphere the first limit is zero outside the sphere, whereas the second is $2R/|x|$ there when the sphere is centered at zero. No boundary trace at a point on the layer is asserted.

## Depends on

- [Has C1 Boundary With Normal](has-c1-boundary-with-normal.md): the side is fixed by the outward normal. Take $\varepsilon$ inside a tubular neighborhood, so the normal offset is embedded.
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): the sign and units are fixed by $-\Delta K=\delta$; integrating $K$ against a surface charge gives its single-layer potential.
- [How a changing tangent space determines the shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/normal-derivative.md): the eigenvalues used below are those of $dn$, the negatives of those of the shape operator under the convention $S=-dn$ on the linked page.

## Proof depends on

- [First fundamental form of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md): in orthonormal principal directions the derivative of $F_\varepsilon$ multiplies lengths by $1+\varepsilon\kappa_j$, where $\kappa_j$ are the eigenvalues of $dn$. The area factor is $J_\varepsilon=(1+\varepsilon\kappa_1)(1+\varepsilon\kappa_2)=1+\varepsilon H+O(\varepsilon^2)$, uniformly on $\Sigma$. Pull both charge integrals back to the same surface. In the first prescription their sum is $\int_\Sigma g(y)[K(x,F_\varepsilon(y))-K(x,y)]\,dS(y)/\varepsilon$. In the second the displaced kernel inside the brackets has the additional factor $J_\varepsilon$.
- [Potential and field of an electric dipole](electric-dipole-potential.md): each matched pair in the first expression is a dipole difference quotient in the source coordinate. Taylor expansion gives $K(x,F_\varepsilon(y))=K(x,y)+\varepsilon n(y)\cdot\nabla_yK(x,y)+O(\varepsilon^2)$. On a fixed compact observation set away from the surface the same expansion holds uniformly after every fixed number of observation derivatives because all source points remain a positive distance away. Multiplying the two expansions, integrating over the finite surface, and dividing by $\varepsilon$ gives both limits and errors.
- [Newton's shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md): outside both concentric spheres a uniform shell has the potential of its total charge placed at the center. With transported charge the two totals cancel exactly. With copied density the net charge is $4\pi((R+\varepsilon)^2-R^2)/\varepsilon$, giving the exterior limit $2R/|x|$ in these Coulomb units. This checks both the sign and the curvature normalization.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=264), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2, (7.2.9), Definition 7.2.2 and Remark 7.2.2, printed p. 254. Definition 7.2.2 identifies the single and double layers, and Remark 7.2.2 suggests a pair of parallel charge layers. The two density prescriptions, their limits and the off-surface error estimates are derived above using the displayed positive Coulomb kernel and the outward normal.
