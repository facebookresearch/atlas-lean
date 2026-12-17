# When a radial geodesic stops minimising

Fix a point $p$ of a connected, complete, smooth finite-dimensional Riemannian manifold without boundary. Take the positive metric, its intrinsic distance $d$ and the genuine exponential $E=\exp_p$. Starting in a unit direction $u$, the shot $\gamma(t)=E(tu)$ has length $t$ up to time $t\geq0$. For how long is there no shorter route to its endpoint?

## Why the endpoint is different

The set of equality times contains a small interval: a sufficiently short normal ray minimises even against paths leaving the normal neighbourhood. If a shorter route existed at an earlier time, following it by the remaining arc would shorten the route at the later time. Thus the equality set is an initial interval, closed at every finite limit by continuity of distance. In contrast, the extension test for $su$ asks for equality at some time strictly larger than $s$. No point at time infinity is needed in either test.

Vary the initial velocity, not the starting point, using $F(a,s)=E(s(u+aw))$. Differentiating in $a$ at zero gives $J_w(s)\in T_{\gamma(s)}M$; the time factor in $dE_{su}(sw)$ comes from varying $su$. The variation starts at $p$ and its initial velocity varies with derivative $w$. Commuting the two derivatives with the torsion-free connection gives $D_sJ_w(0)=w$, and the geodesic variation equation gives the Jacobi equation along $\gamma$. Conversely this linear second-order equation has a unique solution for each pair of initial data. In a parallel frame the coefficients are smooth along the entire complete geodesic: a solution tested on a finite interval extends to all real times. The map $J\mapsto tD_sJ(0)$ identifies the space of fields zero at $0,t$ with $\ker dE_{tu}$ for $t>0$. The initial tangent space is fixed throughout. Since $dE_0$ is the identity and invertibility is open, the first positive singular time exists if there is any; otherwise set it to $+\infty$.

**Before the cut.** Choose $b>t$ at which the ray still minimises. Any other unit-speed minimiser to $\gamma(t)$ must have a different terminal velocity, by backwards uniqueness of the geodesic equation. Joining it to the original tail up to $b$ gives a genuine corner. Fix points just either side in a convex normal neighbourhood. Moving the joint varies the sum of the two short distances with gradient equal to the incoming unit tangent minus the outgoing one. Moving opposite that nonzero difference and reconnecting by short geodesics reduces the total length, a contradiction.

Nor can a nonzero Jacobi field vanish at $0,t$. Extend such a field by zero from $t$ to $b$, calling the result $X$. A constant-speed length minimiser also minimises energy on that fixed interval, so its fixed-endpoint index form $I$ is positive semidefinite, including on continuous, piecewise smooth endpoint-zero fields (or by approximation in the energy norm). Integration by parts on the two pieces gives $I(X,X)=0$ but $I(X,Y)=\langle D_sJ(t),Y(t)\rangle$ for any smooth endpoint-zero test $Y$, using the convention $I=\int(\langle D_sX,D_sY\rangle-\langle R(X,\dot\gamma)\dot\gamma,Y\rangle)\,ds$. The derivative at $t$ is nonzero by uniqueness. Choose $Y$ supported near $t$ with $Y(t)=D_sJ(t)$. A semidefinite form must pair every null vector to zero, as one sees by varying $X+hY$ with both signs of $h$. This contradiction uses the interval **past** the second zero. A Jacobi field vanishing at the terminal point of a minimiser can contribute nullity there without giving a negative direction.

**At a finite cut.** Write $c=c(u)$ and take $t_i>c$ decreasing to $c$. Hopf–Rinow supplies minimising shots $v_i$ to $\gamma(t_i)$ with norms $d(p,\gamma(t_i))<t_i$ tending to $c>0$. Compactness of the unit sphere in the fixed finite-dimensional space $T_pM$ gives a subsequence whose directions tend to $z$. Then $E(cz)=E(cu)$, and the segment in direction $z$ minimises because its length is the endpoint distance $c$. If the minimiser is unique, $z=u$. A regular differential at $cu$ would give a single inverse branch containing both $v_i$ and $t_i u$ in its domain of injectivity for large $i$. They have equal images but unequal norms. Hence uniqueness forces singularity, and no earlier time is conjugate by the interior argument. Conversely, on a segment **known to minimise**, either endpoint conjugacy or a second minimiser excludes the strict interior by the same arguments. An arbitrary collision of two long geodesics does not pass this test.

**From a ray to a ball.** Put $a=\inf_{\|u\|=1}c(u)$. In an open tangent ball of radius $r\leq a$, all nonzero vectors are strictly before their cuts. Equal images therefore give equal lengths (both are the distance from $p$), and uniqueness gives equal vectors. No nonzero one reaches $p$. The differential is invertible throughout, including at zero; these local inverses agree, giving a diffeomorphism onto the image. The image is the open metric ball: use the length bound in one direction and a minimising segment in the other. If $r>a$, some finite $c(u)<r$ supplies a singular vector or a collision **inside** the ball. This proves the radius formula without choosing a direction attaining the infimum or assuming continuity of $c$. In dimension zero the tangent space is zero and both radii in this comparison are infinite.

On a unit circle, the two arcs to the antipode tie at $\pi$ although the exponential is regular everywhere. On a unit round sphere of dimension at least two, the meridians also tie at $\pi$ and varying their initial direction gives a nonzero Jacobi field zero at both poles. Thus the alternatives can hold together; they are not two mutually exclusive kinds of endpoint.

## Expansion

- Define $c(u)$ as the supremum of the finite nonnegative times $t$ with $d(p,\gamma(t))=t$. Show that equality holds up to and including a finite cut time, or at every finite time if $c(u)=+\infty$. For $s>0$, show that $su$ belongs to the strict-extension domain exactly when $s<c(u)$.
- For $t>0$, identify the space of Jacobi fields vanishing at $0$ and $t$ with $\ker dE_{tu}$, so that the multiplicity of conjugacy is the dimension of this kernel.
- For every $0<t<c(u)$, prove that the radial segment is the unique unit-speed minimiser on $[0,t]$ between its endpoints and that $dE_{tu}$ is nonsingular.
- For a radial segment of length $t>0$ known to minimise, prove that $t=c(u)$ exactly when $t$ is its first conjugate time or a distinct unit-speed minimiser on $[0,t]$ has the same endpoints. The two alternatives may both hold.
- Test open tangent balls to identify the pointwise injectivity radius at $p$ with the infimum of $c(u)$ over the unit sphere in $T_pM$, using $+\infty$ for the infimum of the empty set.

## Depends on

- [Geodesic exponential](is-riemannian-exp.md)
- [Strict radial extension](injectivity-domain.md)
- [Pointwise radius](injectivity-radius-at.md)
- [Unit directions at the basepoint](../geodesic-flow/unit-tangent-bundle.md)
- [Jacobi fields along a geodesic](../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Conjugate times along a specified geodesic](../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Proof depends on


- [The exponential at zero](apply-zero.md)
- [Zero in the extension domain](zero-mem-injectivity-domain.md)
- [Geodesic velocity curves](../geodesic-flow/is-geodesic-velocity-curve.md)
- [Distance-realising segments](../../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Metric and geodesic completeness](../hopf-rinow-theorem/hopf-rinow.md)
- [The Jacobi field from varying initial velocity](radial-jacobi-field-formula.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §§16.2–3, 17.4–8, especially Props. 17.26 and 17.32 (pp. 515–516 and 523). The former proves the kernel criterion; the latter states the alternative and refers elsewhere for its proof.
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, Prop. 2.53 and Cor. 2.54 (pp. 221–222), Prop. 3.18 (pp. 274–278): the Jacobi initial-value calculation and radii strictly inside a normal ball. Compare J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, Thm. 2.44 and Lemma 2.45, printed pp. 108–110 (PDF pp. 116–118), in the embedded setting. For the surface proof only, see A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), §18A–B, pp. 149–151.
- [Endpoint Jacobi fields and the exponential kernel](https://github.com/TauCetiProject/TauCeti/blob/57da32e3513e1f8eb468a9f7c25c13c3e8079d77/TauCeti/Geometry/Manifold/Riemannian/Jacobi/ExpKernel.lean#L53-L167), an external treatment with a specified time domain.
- [Tau Ceti Riemannian geometry roadmap, R4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L2588-L2600), for the scope of the cut-time comparison.
